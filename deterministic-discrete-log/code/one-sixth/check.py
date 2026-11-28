"""Exact equality of a coupled mode sum and a sum of coded two-endpoint contractions."""
from itertools import product
from math import prod


def code_table(weights,budget):
    # suffix[j][s] counts all exact-weight completions on variables j onward.
    suffix=[[0]*(budget+1) for _ in range(len(weights)+1)]
    suffix[-1][0]=1
    for j in range(len(weights)-1,-1,-1):
        for s in range(budget+1):
            suffix[j][s]=suffix[j+1][s]
            if s>=weights[j]:
                suffix[j][s]+=suffix[j][s-weights[j]]
    return suffix


def unrank(weights,suffix,total,rank):
    if not 0<=rank<suffix[0][total]:
        return None
    result=[]
    for j,w in enumerate(weights):
        for exponent in range(total//w+1):
            count=suffix[j+1][total-w*exponent]
            if rank<count:
                result.append(exponent)
                total-=w*exponent
                break
            rank-=count
    assert total==0 and rank==0
    return tuple(result)


def child(g,incident,pinned,modulus):
    value=3+g+2*pinned
    for index,source,target,exponent in incident:
        assert source==g or target==g
        factor=(5+index+2*g+pinned if source==g else 7+index+g-pinned)
        value=(value*pow(factor,exponent,modulus) + (index+1)*exponent**2)%modulus
    return value


def run():
    # Same unordered pair carries variables travelling in opposite directions.
    modes=((0,1,1),(1,0,2),(1,2,1),(2,3,3),(3,1,2),(0,1,3))
    endpoints=sorted({tuple(sorted((s,t))) for s,t,_ in modes})
    by_pair={e:[i for i,(s,t,_) in enumerate(modes) if tuple(sorted((s,t)))==e] for e in endpoints}
    weights={e:[modes[i][2] for i in by_pair[e]] for e in endpoints}
    totals=invalid=unique=0
    for precision in (2,4,6,8):
        modulus=1<<precision
        guarded={}
        suffix={e:code_table(weights[e],precision-1) for e in endpoints}
        for alloc in product(range(precision),repeat=len(endpoints)):
            if sum(alloc)>=precision:
                continue
            ways=[suffix[e][0][s] for e,s in zip(endpoints,alloc)]
            if 0 in ways:
                continue
            widths=[(n-1).bit_length() for n in ways]
            assert prod(ways)<=1<<sum(widths)
            for ranks in product(*(range(1<<w) for w in widths)):
                per_group=[[] for _ in range(4)]
                bad=False
                for e,s,rank in zip(endpoints,alloc,ranks):
                    values=unrank(weights[e],suffix[e],s,rank)
                    if values is None:
                        bad=True
                        break
                    for i,exponent in zip(by_pair[e],values):
                        src,dst,_=modes[i]
                        per_group[src].append((i,src,dst,exponent))
                        per_group[dst].append((i,src,dst,exponent))
                if bad:
                    invalid+=1
                    continue
                normalized=tuple(tuple(sorted(gr)) for gr in per_group)
                assert normalized not in guarded
                guarded[normalized]=1
        for pins in product((0,1),repeat=4):
            direct=0
            visits=0
            for gamma in product(*(range((precision-1)//w+1) for _,_,w in modes)):
                if sum(w*e for (_,_,w),e in zip(modes,gamma))>=precision:
                    continue
                visit=[[ (i,s,t,gamma[i]) for i,(s,t,_) in enumerate(modes) if g in (s,t)] for g in range(4)]
                assert tuple(map(tuple,visit)) in guarded
                direct+=prod(child(g,visit[g],pins[g],modulus) for g in range(4))
                visits+=1
            assert visits==len(guarded)
            coded=sum(prod(child(g,groups[g],pins[g],modulus) for g in range(4)) for groups in guarded)
            assert coded%modulus==direct%modulus
            totals+=1
        unique+=len(guarded)
    print('pointwise two-endpoint sums',totals,'distinct admissible mode vectors across budgets',unique,
          'unused binary codes rejected',invalid)


if __name__=='__main__':
    run()
