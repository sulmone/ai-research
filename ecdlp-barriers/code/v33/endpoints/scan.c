// Exact content of fully pinned rows of Package C, on little-endian x86-64.
#include <assert.h>
#include <inttypes.h>
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAXL=32, MAXD=64, PREC=256, EXTRA=2, NBITS=32+64*EXTRA,
       TILE=2048, KEEP=20, LIMIT=2*MAXL*PREC };
typedef struct { uint64_t limb[4]; } U256;
typedef struct { uint32_t *first; uint64_t *extra[EXTRA]; } Keys;
typedef struct {
    U256 w[MAXL][MAXD];
    Keys half[2];
    int level[NBITS], degree[NBITS];
} Row;
typedef struct { int t; Row row[MAXL]; } Center;
typedef struct { uint64_t count; uint32_t first[KEEP]; unsigned saved; } Bin;
typedef struct { uint64_t capped, slow; int maxrow; } Audit;

static int L, D, N, threshold = LIMIT+1;
static FILE *weights;

static void *alloc(size_t n, size_t size) {
    void *p=calloc(n,size);
    if (!p) { perror("calloc"); exit(2); }
    return p;
}

static U256 add(U256 a, U256 b) {
    uint64_t carry=0;
    for (int i=0;i<4;i++) {
        __uint128_t tmp=(__uint128_t)a.limb[i]+b.limb[i]+carry;
        a.limb[i]=(uint64_t)tmp;
        carry=tmp>>64;
    }
    return a;
}

static int valuation(U256 a) {
    for (int i=0;i<4;i++)
        if (a.limb[i]) return 64*i+__builtin_ctzll(a.limb[i]);
    return PREC;
}

static void make_row(Row *r, U256 entries[2*MAXL-1][MAXD], int x) {
    U256 one={{1}};
    int floor[MAXD];
    for (int j=0;j<D;j++) {
        floor[j]=j ? PREC : 0;
        for (int y=0;y<L;y++) {
            U256 z=entries[y-x+L-1][j];
            if (x==y && j==0) z=add(z,one);
            r->w[y][j]=z;
            int v=valuation(z);
            if (v<floor[j]) floor[j]=v;
        }
    }
    int nb=0;
    for (int v=0;v<PREC && nb<NBITS;v++)
        for (int j=0;j<D && nb<NBITS;j++)
            if (floor[j]<=v) { r->level[nb]=v; r->degree[nb++]=j; }
    assert(nb==NBITS);
    // The packed prefix only needs low limbs. Higher bits use the U256 fallback.
    assert(r->level[NBITS-1]<64);
    uint64_t *sums=alloc(N,sizeof(*sums));
    for (int side=0;side<2;side++) {
        Keys *h=&r->half[side];
        h->first=alloc(N,sizeof(*h->first));
        for (int k=0;k<EXTRA;k++) h->extra[k]=alloc(N,sizeof(uint64_t));
        for (int j=0;j<D;j++) {
            if (floor[j]>r->level[NBITS-1]) continue;
            sums[0]=side && j==0;
            for (int b=0;(1<<b)<N;b++) {
                uint64_t w=r->w[side*(L/2)+b][j].limb[0];
                if (side) w=-w;
                for (int i=0;i<(1<<b);i++) sums[(1<<b)+i]=sums[i]+w;
            }
            for (int n=0;n<NBITS;n++) {
                if (r->degree[n]!=j) continue;
                int v=r->level[n];
                if (n<32) {
                    uint32_t bit=UINT32_C(1)<<(31-n);
                    for (int i=0;i<N;i++)
                        h->first[i]|=(uint32_t)(-(int64_t)((sums[i]>>v)&1))&bit;
                } else {
                    int k=(n-32)/64;
                    uint64_t bit=UINT64_C(1)<<(63-(n-32)%64);
                    for (int i=0;i<N;i++)
                        h->extra[k][i]|=(0-((sums[i]>>v)&1))&bit;
                }
            }
        }
    }
    free(sums);
}

static Center *make_center(int t) {
    Center *c=alloc(1,sizeof(*c));
    c->t=t;
    U256 entries[2*MAXL-1][MAXD];
    int index=t+L-(t>0);
    long stride=(long)(2*L-1)*D*sizeof(U256);
    if (fseek(weights,index*stride,SEEK_SET)) { perror("weights seek"); exit(2); }
    for (int d=0;d<2*L-1;d++)
        if (fread(entries[d],sizeof(U256),D,weights)!=(size_t)D) {
            fprintf(stderr,"short weights file\n"); exit(2);
        }
    #pragma omp parallel for schedule(static)
    for (int x=0;x<L;x++) make_row(&c->row[x],entries,x);
    return c;
}

static void free_center(Center *c) {
    for (int x=0;x<L;x++) for (int s=0;s<2;s++) {
        free(c->row[x].half[s].first);
        for (int k=0;k<EXTRA;k++) free(c->row[x].half[s].extra[k]);
    }
    free(c);
}

static int full_row(const Row *r, uint32_t state) {
    int best=PREC;
    for (int j=0;j<D;j++) {
        U256 z={{0}};
        if (j==0) memset(&z,0xff,sizeof(z)); // -1 mod 2^256
        for (uint32_t m=state;m;m&=m-1) z=add(z,r->w[__builtin_ctz(m)][j]);
        int v=valuation(z);
        if (v<best) best=v;
    }
    return best;
}

static int tail(const Row *r,int lo,int hi,Audit *a) {
    for (int k=0;k<EXTRA;k++) {
        uint64_t diff=r->half[0].extra[k][lo]^r->half[1].extra[k][hi];
        if (diff) return r->level[32+64*k+__builtin_clzll(diff)];
    }
    a->slow++;
    int v=full_row(r,(uint32_t)hi*N+lo);
    a->capped+=(v==PREC);
    return v;
}

static void contents(const Center *c,int hi,int start,int len,uint16_t *tot,Audit *audit) {
    memset(tot,0,len*sizeof(*tot));
    __m512i largest=_mm512_setzero_si512();
    for (int x=0;x<L;x++) {
        const Row *r=&c->row[x];
        const uint32_t high=r->half[1].first[hi];
        const uint32_t *low=r->half[0].first+start;
        __m512i h=_mm512_set1_epi32(high);
        __m512i tab0=_mm512_loadu_si512(r->level);
        __m512i tab1=_mm512_loadu_si512(r->level+16);
        int i=0;
        for (;i+16<=len;i+=16) {
            __m512i d=_mm512_xor_si512(h,_mm512_loadu_si512(low+i));
            __m512i v=_mm512_permutex2var_epi32(tab0,_mm512_lzcnt_epi32(d),tab1);
            unsigned miss=_mm512_testn_epi32_mask(d,d);
            if (__builtin_expect(miss!=0,0)) {
                int fix[16];
                _mm512_storeu_si512(fix,v);
                while (miss) {
                    int lane=__builtin_ctz(miss);
                    fix[lane]=tail(r,start+i+lane,hi,audit);
                    miss&=miss-1;
                }
                v=_mm512_loadu_si512(fix);
            }
            largest=_mm512_max_epi32(largest,v);
            __m256i s=_mm256_loadu_si256((const __m256i *)(tot+i));
            _mm256_storeu_si256((__m256i *)(tot+i),_mm256_add_epi16(s,_mm512_cvtepi32_epi16(v)));
        }
        for (;i<len;i++) {
            uint32_t d=high^low[i];
            int v=d ? r->level[__builtin_clz(d)] : tail(r,start+i,hi,audit);
            tot[i]+=v;
            if (v>audit->maxrow) audit->maxrow=v;
        }
    }
    int m=_mm512_reduce_max_epi32(largest);
    if (m>audit->maxrow) audit->maxrow=m;
}

static int cmpstate(const void *a,const void *b) {
    uint32_t x=*(const uint32_t *)a,y=*(const uint32_t *)b;
    return (x>y)-(x<y);
}

static void record(Bin *bins,int v,uint32_t state) {
    Bin *b=bins+v;
    b->count++;
    if (b->saved<KEEP) b->first[b->saved++]=state;
}

static int scan(int t,int other,int sample,int dump) {
    double start_time=omp_get_wtime();
    Center *c=make_center(t), *e=other ? make_center(other) : NULL;
    double built=omp_get_wtime();
    int channels=other ? 3 : 1, threads=omp_get_max_threads();
    int bound=other ? 2*L*PREC : L*PREC;
    size_t stride=(size_t)channels*(bound+1);
    Bin *bins=alloc(threads*stride,sizeof(*bins));
    Audit *audit=alloc(threads,sizeof(*audit));
    int tile=N<TILE ? N : TILE;
    uint64_t all=(uint64_t)N*N, size=sample ? (UINT64_C(1)<<20) : all;
    assert(size<=all);
    uint64_t tasks=size/tile, ntiles=all/tile;
    uint16_t *matrix=dump ? alloc(all,sizeof(*matrix)) : NULL;
    #pragma omp parallel
    {
        int id=omp_get_thread_num();
        Bin *local=bins+id*stride;
        uint16_t left[TILE],right[TILE];
        #pragma omp for schedule(static)
        for (uint64_t i=0;i<tasks;i++) {
            // The odd multiplier permutes tile IDs modulo a power of two.
            uint64_t idx=sample ? (i*UINT64_C(2654435761))&(ntiles-1) : i;
            uint64_t base=idx*tile;
            int hi=base/N,lo=base%N;
            contents(c,hi,lo,tile,left,&audit[id]);
            if (other) contents(e,hi,lo,tile,right,&audit[id]);
            for (int j=0;j<tile;j++) {
                uint32_t state=(uint32_t)(base+j);
                record(local,left[j],state);
                if (other) {
                    record(local+(bound+1),right[j],state);
                    record(local+2*(bound+1),left[j]+right[j],state);
                    if (left[j]+right[j]>=threshold)
                        printf("HIT %08"PRIx32" %u %u %u\n",state,left[j],right[j],left[j]+right[j]);
                }
            }
            if (dump) memcpy(matrix+base,left,tile*sizeof(*left));
        }
    }
    if (dump) {
        char name[64];
        snprintf(name,sizeof(name),"small-L%d-t%d.u16",L,t);
        FILE *f=fopen(name,"wb");
        if (!f || fwrite(matrix,sizeof(*matrix),all,f)!=all || fclose(f)) {
            perror(name); exit(2);
        }
        free(matrix);
    }
    uint64_t capped=0,slow=0;
    int maxrow=0;
    for (int id=0;id<threads;id++) {
        capped+=audit[id].capped; slow+=audit[id].slow;
        if (audit[id].maxrow>maxrow) maxrow=audit[id].maxrow;
    }
    double done=omp_get_wtime();
    printf("RUN L=%d t=%d other=%d states=%"PRIu64" threads=%d maxrow=%d capped=%"PRIu64
           " fallback256=%"PRIu64" build=%.6f scan=%.6f\n",
           L,t,other,size,threads,maxrow,capped,slow,built-start_time,done-built);
    uint32_t *examples=alloc((size_t)threads*KEEP,sizeof(*examples));
    for (int ch=0;ch<channels;ch++) {
        int label=ch==0 ? t : ch==1 ? other : 0;
        uint64_t sum=0;
        for (int v=0;v<=bound;v++) {
            uint64_t count=0;
            unsigned n=0;
            for (int id=0;id<threads;id++) {
                Bin *b=bins+id*stride+ch*(bound+1)+v;
                count+=b->count;
                memcpy(examples+n,b->first,b->saved*sizeof(*examples));
                n+=b->saved;
            }
            if (!count) continue;
            qsort(examples,n,sizeof(*examples),cmpstate);
            printf("BIN %d %d %"PRIu64,label,v,count);
            for (unsigned j=0;j<n && j<KEEP;j++) printf(" %08"PRIx32,examples[j]);
            putchar('\n');
            sum+=count;
        }
        assert(sum==size);
    }
    fflush(stdout);
    free(examples); free(audit); free(bins); free_center(c);
    if (e) free_center(e);
    return capped!=0;
}

int main(int argc,char **argv) {
    if (argc<4) {
        fprintf(stderr,"usage: scan L endpoints|interior|all sample|full [pair threshold]\n"
                       "       scan L query t hex_state ...\n");
        return 2;
    }
    L=atoi(argv[1]); assert(L==4 || L==8 || L==16 || L==32);
    D=2*L; N=1<<(L/2);
    char name[64]; snprintf(name,sizeof(name),"weights%d.bin",L);
    weights=fopen(name,"rb"); if (!weights) { perror(name); return 2; }
    if (!strcmp(argv[2],"query")) {
        char *end;
        long t=strtol(argv[3],&end,10);
        if (*end || !t || t < -L || t>=L || argc<5) return 2;
        Center *c=make_center((int)t);
        Audit a={0};
        int tile=N<TILE ? N : TILE;
        uint16_t totals[TILE];
        for (int arg=4;arg<argc;arg++) {
            uint64_t s=strtoull(argv[arg],&end,16);
            if (!*argv[arg] || *end || s>=(UINT64_C(1)<<L)) return 2;
            int lo=s%N, start=(lo/tile)*tile;
            contents(c,s/N,start,tile,totals,&a);
            printf("%08"PRIx64" %ld %u\n",s,t,totals[lo-start]);
        }
        free_center(c); fclose(weights);
        return a.capped!=0;
    }
    if (argc>5) return 2;
    if (argc==5) {
        char *end;
        long n=strtol(argv[4],&end,10);
        if (!*argv[4] || *end || n<0 || n>LIMIT || strcmp(argv[2],"endpoints")) return 2;
        threshold=(int)n;
    }
    int sample=!strcmp(argv[3],"sample");
    assert(sample || !strcmp(argv[3],"full"));
    int failed=0;
    if (!strcmp(argv[2],"endpoints")) failed=scan(1-L,L-1,sample,0);
    else if (!strcmp(argv[2],"interior")) {
        for (int t=3-L;t<L-1;t+=2) failed|=scan(t,0,sample,0);
    } else if (!strcmp(argv[2],"all") && L<=16 && !sample) {
        for (int t=-L;t<L;t++) if (t) failed|=scan(t,0,0,1);
    } else { fprintf(stderr,"invalid mode\n"); return 2; }
    fclose(weights);
    return failed;
}
