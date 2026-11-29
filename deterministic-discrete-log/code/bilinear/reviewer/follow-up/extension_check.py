"""Separate finite controls for the suggested extension-field variant."""
from itertools import product


class Field:
    def __init__(self,p,polynomial):
        self.p=p; self.f=polynomial; self.k=len(polynomial)-1; self.q=p**self.k

    def digits(self,a):
        out=[]
        for _ in range(self.k):
            a,r=divmod(a,self.p);out.append(r)
        return out

    def lift(self,digits):
        return sum(x%self.p*self.p**i for i,x in enumerate(digits))

    def add(self,x,y):
        return self.lift([a+b for a,b in zip(self.digits(x),self.digits(y))])

    def mul(self,x,y):
        coeff=[0]*(2*self.k-1)
        for i,a in enumerate(self.digits(x)):
            for j,b in enumerate(self.digits(y)):
                coeff[i+j]+=a*b
        for j in reversed(range(self.k,len(coeff))):
            for i,c in enumerate(self.f[:-1]):
                coeff[j-self.k+i]-=coeff[j]*c
        return self.lift(coeff[:self.k])

    def power(self,x,e):
        out=1
        while e:
            if e&1:
                out=self.mul(out,x)
            x=self.mul(x,x)
            e//=2
        return out


def check(F):
    n=F.q-1
    add=[[F.add(a,b) for b in range(F.q)] for a in range(F.q)]
    mul=[[F.mul(a,b) for b in range(F.q)] for a in range(F.q)]
    assert all(F.power(a,n)==1 for a in range(1,F.q))
    wrapped=0
    for a in range(1,F.q):
        order=n
        # Emulate the order reduction using the distinct prime factors of n.
        for ell in range(2,n+1):
            if n%ell==0 and all(ell%d for d in range(2,1+int(ell**.5))):
                while order%ell==0 and F.power(a,order//ell)==1:
                    order//=ell
        for h in range(1,F.q):
            count=0
            for i in range(order):
                z=mul[h][F.power(a,n-i if i else 0)]
                total=0;v=1
                for _ in range(n):
                    total=add[total][v];v=mul[v][z]
                assert total==(n%F.p if F.power(a,i)==h else 0)
                if total:
                    count+=1
            assert count==int(F.power(h,order)==1)
            actual=n//order if count else 0
            wrapped+=actual>=F.p
    return n*n,wrapped


def digit_check(F):
    # Independent coordinate-bit expansion of each product of three field weights.
    pbits=(F.p-1).bit_length()
    def atoms(x):
        return [(j,i) for j,w in enumerate(F.digits(x)) for i in range(pbits) if w>>i&1]
    alpha=F.p if F.k>1 else (-F.f[0])%F.p
    for x,y,z in product(range(F.q),repeat=3):
        total=0
        for u,v,w in product(atoms(x),atoms(y),atoms(z)):
            coeff=pow(2,u[1]+v[1]+w[1],F.p)
            term=F.mul(coeff,F.power(alpha,u[0]+v[0]+w[0]))
            total=F.add(total,term)
        assert total==F.mul(F.mul(x,y),z)


if __name__=='__main__':
    for F in (Field(2,(1,1,1)),Field(2,(1,1,0,1)),Field(3,(1,0,1)),Field(5,(2,0,1))):
        cases,wrapped=check(F)
        if F.q<=9: digit_check(F)
        print("Field size / unit pairs / full counts reaching the characteristic:",F.q,cases,wrapped)
