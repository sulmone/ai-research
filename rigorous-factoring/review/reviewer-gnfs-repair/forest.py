"""Small exact tests of public rows with up to two large labels, over F_2."""
from itertools import combinations,product


def rank(rows):
    piv={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k not in piv:
                piv[k]=x
                break
            x^=piv[k]
    return len(piv)


def check():
    tested=0
    f=2
    # Coordinates 0,1 are free. The remaining three are the large labels.
    masks=(0,1,2,4,3,5,6)
    for a,b in combinations(masks,2):
        for x,y in product(range(4),repeat=2):
            E=[a<<f|x,b<<f|y]
            parent=list(range(4)) # vertex 3 is the dummy
            def root(j):
                while j!=parent[j]:
                    j=parent[j]
                return j
            for idx in (a,b):
                vs=[j for j in range(3) if idx>>j&1]
                if len(vs)==1:
                    vs.append(3)
                if vs:
                    parent[root(vs[0])]=root(vs[1])
            def project(row):
                total=0
                for j in range(3):
                    if row>>(f+j)&1 and root(j)!=root(3):
                        total^=1<<root(j)
                return total
            for priv in ((1,2,4,7),(3,17,26,20),(7,12,19,30),(0,0,0,0)):
                actual=len(priv)-(rank(E+list(priv))-rank(E))
                projected=len(priv)-rank(map(project,priv))
                assert max(0,projected-f)<=actual<=projected
                tested+=1
    return tested


if __name__=="__main__":
    print("Exact private-dependency bounds checked:",check())
