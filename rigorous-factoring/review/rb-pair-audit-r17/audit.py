"""Independent certificate for the two r17 schedules. No submitted code is imported."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import ceil, floor, isqrt

def qlist(s):
    return list(map(Q, s.split()))

START = [qlist(row) for row in (
    '1.52 1.194 1.350 2.140 1.364', '2 1.103 1.418 2.434 1.422',
    '2.8 .991 1.566 3.159 1.570', '3.7 .917 1.737 4.089 1.741',
    '4.5 .886 1.861 4.804 1.865', '5 .869 1.936 5.262 1.940')]
RATIO, SHRINK, SLOPE = qlist('.64 .32 .51')
n = 2**800 + 37
mb = n.bit_length()

def dec(x):
    with localcontext() as ctx:
        ctx.prec = 34
        return Decimal(x.numerator)/Decimal(x.denominator)

def down(x, places):
    return Q(floor(x*10**places), 10**places)

def root_hi(x):
    return Q(isqrt(floor(x*2**320))+1,2**160)

def degree(k):
    target = ceil(k**3 * n / mb)
    low, high = 0, 1 << ((target.bit_length()+2)//3)
    while high-low > 1:
        mid = (high+low)//2
        if mid**3 < target:
            low = mid
        else:
            high = mid
    return high if high%2 else high+1

def schedule(close):
    if close:
        C,b,k0,T,v,ell,xi = qlist('1.955393695276216 .823894452002228644954502 1.094562737612830159885295 .661516828066160552720621 5.83611366502494976316034 .707106781186547524401 1e-23')
        m, ordinary, bridges, precision = 2**65, 215, 37, 30
    else:
        C,b,k0,T,v,ell,xi = qlist('1.9554 .823885 1.09458 .661500 5.835 .70710679 1e-9')
        m, ordinary, bridges, precision = 2**20, 100, 11, 14
    J = C-b-2*xi
    d = degree(k0)
    eB = ceil(b*d*mb/k0)
    costs = {}
    margins = {}
    def save(name, val, label):
        assert val > 0, (name,label,val)
        if name not in margins or margins[name][0] > val:
            margins[name] = val,label
    def box(label,k,g,u,y,debits):
        R = 1/(3*k*b)
        a = (k*g/3+R)/y
        j = a+R/u
        area = (2*g-sum(debits))*b
        isbridge = len(debits)==2 or 'cleanup' in label
        family = 'bridge' if isbridge else 'ordinary'
        save(family+' area',area-j-2*xi,label)
        save(family+' G.38',(15*g*b/k-18/k**3)/32,label)
        for name,val in [('mask', b-R/u),('endpoint',g*b/k),('height',Q(15,4)-1/k**3),
                         ('point',36*k/25-a-xi),('joint',25*k/12-j-xi),
                         ('variance',area-R/u),('base denominator',g-1)]:
            save(name,val,label)
        if isbridge:
            save('phase power',3*y-g,label)
            save('radius tail',8*b*y-2*a,label)
        da = degree(k)
        assert (da-2)**3*mb < k**3*n <= da**3*mb
        sigma = 4*isqrt(da)*eB
        logM0,logM1 = (n-1)//da-1, Q(n,da)
        width, yf = ceil(g*eB), ceil(y*eB)
        debit = sum(ceil(t*eB) for t in debits)
        raw = logM1+sigma+da*width+da+40*mb
        assert width > eB+6 and 2*width-debit > (j+2*xi)*da*mb/k
        assert 2*raw<n-1 and logM1+sigma+da+40*mb<Q(15,4)*da**2*mb
        assert sigma>2*width+3*max(ceil(t*eB) for t in debits)+100*mb
        assert 15*(logM0+da*(width-1))>33*(logM1+3*width+debit)+32*da
        assert k*raw/(3*da*yf)+(R/u)*(1+Q(width+1,logM0))<j+xi/2
        print('BOX',label,'out',u,'debits',*debits,'area',area-j-2*xi,
              'period',(15*g*b/k-18/k**3)/32,'joint',j)
        return b+2*xi+j
    u=Q(1)
    for i in range(1,ordinary+1):
        k=2*(1+1/u)/(3*b*J)
        g=3*J/(2*k)
        parent=down(2*g-(J+3*xi)/b,precision)
        assert parent>u
        assert box(f'ordinary {i}',k,g,u,1,[parent])==C
        u=parent
    print('LAST ORDINARY',u,dec(u))
    assert u == Q('1.361633844721269273628687634027' if close else '1.37317872587874')
    costs['ordinary raw allowance']=C
    for i in range(1,bridges+1):
        if close and i<=6:
            parent,k,h,ge,gc=START[i-1]
        else:
            eta,delta = (Q('1e-22'),xi) if close else (Q('1e-6'),Q('1e-7'))
            k=(Q(11,5)+1/u)/(3*b*J)+eta
            if not close and i<=2:
                k=Q('1.182' if i==1 else '1.055')
            R=1/(3*k*b)
            gc=3*(J-R*(1+1/u))/k-delta
            h=(gc if close else min(u,gc,2*gc-(J+3*xi)/b))-eta
            ge=3*((J-R/u)*h-R)/k-delta
            edge=ge if close else min(ge,2*ge-h-(J+3*xi)/b)
            parent=min(v,down(edge-eta,30 if close else 6))
        assert 1<h<u<parent<ge and h<gc
        assert ceil(h*eB)<ceil(u*eB)<ceil(parent*eB)<ceil(ge*eB)-6
        assert ceil(h*eB)<ceil(gc*eB)-6
        for which,g,y,forced in [('entry',ge,h,[parent,h]),('cleanup',gc,1,[h])]:
            label=f'bank {i:02d} {which}'
            costs[label]=box(label,k,g,u,y,forced)
        u=parent
    assert u==v
    assert 2*ell**2>1
    tau=2*ell
    A=3*tau*T/m
    last=(Q(2,3)/T**2-A*Q((m-1)*m*(2*m-1),6*m*m))
    assert last>0
    shape=b+xi+((m-1)*A+last)/3
    costs['shape draw']=shape
    costs['each private screen']=shape+tau*T/m
    z=3*k0*T**2/2
    H=(Q(1,2)+Q(1,100*m))*z
    x=RATIO*H
    frac=1-Q(1,2*m)
    assert 0<z<1 and H<frac*z and 15*(1+H-z)>33*x
    assert 2*H-z==z/(50*m)
    R=1/(3*k0*b)
    g=(b+3*xi+R*(1+2*H+1/v))/(2*b-k0/3)
    a0=k0*g/3+(1+2*H)*R
    af=k0*SLOPE/(3*SHRINK)
    at=k0/(3*RATIO)
    for label,point,rational,test in (
        ('near',a0,R/v,0),('far',af,R*(1+SLOPE*x),Q('2.01')*root_hi(2*SHRINK*x/(3*k0))),
        ('top',at,R,tau*root_hi(2*x/(3*k0)))):
        costs['old '+label+' raw']=b+2*xi+point+rational
        costs['old '+label+' recognition']=b+2*xi+point+test
        assert point+xi<36*k0/25 and point+rational+xi<25*k0/12
    for name,margin in {
        'own area':(2*H-z)/m**2, 'near mean':(2*g-1)*b-a0-R/v-2*xi,
        'far variance':(2*g-1)*b-R*(1+SLOPE*x),'width':g-1,'mask':b-R/v,
        'G.12':15-33*x,'G.17':15*(1+H-z)-33*x,'G.32':2*H/k0**3+g*b/k0,
        'G.38':(15*(1+2*H+g*b*k0**2)-33)/(32*k0**3),
        'G.57':Q(15,4)-(1+2*H)/k0**3,'raw':Q(1,2)-H,
        'padding':2*H-3*x,'width ceiling':H-SLOPE*x,
        'saddle slope':SHRINK*(g+(1+2*H)/(k0**2*b))-SLOPE}.items():
        save('old '+name,margin,'original field')
    assert (2*g-1)*b-a0-R/v==3*xi
    costs.update({'base table':b,'probe setup':Q(0),'small-divisor batch':Q(0),
                  'retained labels and signs':b,'admissions':b+xi,'dense assembly':2*b,
                  'expanded sign allowance':2*b,'sparse dependence':2*b,
                  'products and roots':35*b/17})
    assert len(costs)==18+2*bridges and max(costs.values())==C
    print('FIXED',ordinary,bridges,'budget',C,'improvement',Q(49,25)-C)
    for name,val in sorted(costs.items(),key=lambda p:-p[1]):
        print('RANK',name,'cost',val,'gap',C-val,'(gap decimal)',dec(C-val))
    for name,(val,label) in margins.items():
        print('MIN',name,label,val,dec(val))
    # Bound all unexpanded prefixes even on the smallest possible n.
    power=297 if close else 130
    assert 2**(power-ordinary-2*bridges)>=1+ordinary+bridges
    # Integer top guards: express M bounds as a relative error in its logarithm.
    Mlo,Mhi=(n-1)//d-1,Q(n,d)
    assert ((2*H-z)*Mlo-z*(Mhi-Mlo))/m**2>8
    assert z/m**2*(frac*Mlo-(m-1)**2*(Mhi-Mlo))>8  # minimum consecutive band gap >= f z/m^2
    assert (frac*z*Mlo-H*Mhi)/m**2>8 and x*Mlo/m**2>eB+8
    assert (H*Mlo-x*Mhi)/m**2>8
    # Check integer changes of regime and six complete old paths.
    K=isqrt(d)*eB
    def next_excess(E):
        W=ceil(g*eB+SLOPE*E)
        child=eB+floor(SHRINK*E)
        assert child+6<W<=ceil(H*Mhi) and child<eB+E
        rat=R*(1+Q(W+1,Mlo))
        expected=af+R*(1+SLOPE*x)
        if E<=K:
            rat/=v
            expected=a0+R/v
        assert k0*(Mhi+2*ceil(H*Mhi)+d*W+d+40*mb)/(3*d*child)+rat<expected+xi
        assert 2*W-eB-E>(expected+2*xi)*d*mb/k0
        return child-eB
    for E in (1,2,K-1,K,K+1):
        next_excess(E)
    depths=[]
    for i in (1,2,m//8,m//2,m-1,m):
        E=floor(x*Mhi*i*i/m**2)-eB
        depth=1
        while E>0:
            E=next_excess(E)
            depth+=1
        depths.append(depth)
    print('old integer depths',depths)
    # Uniform finite tuple-size bounds used in the r16 argument.
    Hexp=2**(74 if close else 28)  # log2 n for the separate tuple check
    zmin=z/m**2
    alpha=min(A,last)/k0
    assert zmin>Q(1,2**(2*m.bit_length()+4)) and alpha>Q(1,2**(m.bit_length()+6))
    # Epriv >= zmin sqrt(n)/2, tuples >= alpha n^(1/4)/8.
    # log2(tuple count) dominates 24m; Epriv dominates 12m.
    assert Hexp//4-m.bit_length()-10>24*m and Hexp//2-2*m.bit_length()-6>(12*m).bit_length()
    return costs

if __name__=='__main__':
    schedule(False)
    schedule(True)
