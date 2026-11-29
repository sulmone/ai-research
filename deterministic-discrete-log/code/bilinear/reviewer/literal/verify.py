"""Check physical incidence, unique arithmetic traces and all selected block predicates."""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

impl=run_path(str(Path(__file__).with_name("graph.py")))
build,complete=impl['build'],impl['complete']


def incidence(net):
    V,E=complete(net)
    ports=Counter(x for edge in E for x in edge)
    assert ports==Counter((v,j) for v,(_,edges) in enumerate(V) for j in range(len(edges)))
    for (u,i),(v,j) in E:
        assert (V[u][0]=='subdivision')!=(V[v][0]=='subdivision')
        assert V[u][1][i]==V[v][1][j]
    return V,E


def check_trace(net,V,bits):
    result=True
    for i,(kind,ports) in enumerate(V):
        vals=[bits[w] for w in ports]
        if kind=='gate':
            result &= bool(net.gates[i].entry(vals))
        elif kind!='cap':
            result &= all(x==vals[0] for x in vals)
    return result


if __name__=='__main__':
    queries=traces=0
    for p,a,h,width,limit,pin in ((2,1,1,1,1,None),(5,2,4,3,4,0),(7,2,1,3,6,None)):
        b=(p-1).bit_length()
        num=(b+width-1)//width+(2*b+width-1)//width
        total=0
        for selection in product(range(b),repeat=num):
            net,z=build(p,a,h,limit,pin,width,selection)
            V,E=incidence(net)
            C=0
            for i,j in product(range(1<<b),repeat=2):
                vals,ok=net.assignment(i,j)
                assert sum(vals[w]<<k for k,w in enumerate(z))==i*j
                # Independently check every physical node on two boundary traces per query.
                if (i,j) in ((0,0),((1<<b)-1,(1<<b)-1)):
                    assert check_trace(net,V,vals)==ok
                C+=ok
                traces+=1
            total=(total+C*pow(2,sum(selection),p))%p
            queries+=1
        expected=sum(pow(a,i,p)==h and (pin is None or i>>pin&1) for i in range(limit))
        assert total*pow(p-1,-1,p)%p==expected
        print("p / recovered query count / physical edges / maximum degree:",
              p,expected,len(E),max(len(ports) for _,ports in V))
    net,z=build(7,3,2,6,None,3,(0,0,0))
    vals,_=net.assignment(2,3)
    arithmetic=[g for g in net.gates if g.outputs and any(g.outputs)]
    assert all(g.entry([vals[w] for w in g.ports()]) for g in arithmetic)
    for gate in arithmetic:
        pins=[vals[w] for w in gate.ports()]
        pins[-1]^=1
        assert not gate.entry(pins)
    print("Complete wire graphs / input traces / rejected single-gate corruptions:",
          queries,traces,len(arithmetic))
