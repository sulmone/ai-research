"""Rational enclosing intervals, independent bisections and guard checks for (27)."""
from fractions import Fraction as Q
from math import isqrt
from audit import START, dec

class I:
    def __init__(self, lo, hi=None):
        if isinstance(lo,I):
            self.lo,self.hi=lo.lo,lo.hi
        else:
            self.lo,self.hi=Q(lo),Q(lo if hi is None else hi)
        assert self.lo<=self.hi
    def __add__(self,x):
        x=I(x)
        return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,x):
        return self+-I(x)
    def __rsub__(self,x):
        return I(x)+-self
    def __mul__(self,x):
        x=I(x)
        p=[a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x)
        assert x.lo*x.hi>0
        return self*I(1/x.hi,1/x.lo)
    def __rtruediv__(self,x):
        return I(x)/self
    def __pow__(self,n):
        assert self.lo>=0 and n>=0
        return I(self.lo**n,self.hi**n)
    def sqrt(self):
        scale=1<<160
        return I(Q(isqrt(self.lo*scale**2//1),scale),Q(1+isqrt(self.hi*scale**2//1),scale))
    def positive(self):
        assert self.lo>0,(dec(self.lo),dec(self.hi))
    def show(self):
        return str(dec(self.lo))+' .. '+str(dec(self.hi))

low=Q('1.955393695276215')
high=Q('1.955393695276216')
def partition(start,end,n):
    for i in range(n):
        yield I(start+(end-start)*i/n,start+(end-start)*(i+1)/n)

def verify(c,endpoint=False):
    b=(c-(c**2-8*c.sqrt()/3).sqrt())/2
    j=c-b
    L=9*b*j**2
    def Z(u):
        return 1/(I(11)/5+1/u)
    def F(u):
        z=Z(u)
        return Q(66,25)*L**2*z**4-L*z**2
    # For each point c in the input interval, f(u)-u is strictly decreasing here.
    for u in partition(Q(5),Q('5.84'),16):
        z=Z(u)
        deriv=(Q(264,25)*L**2*z**3-2*L*z)*(z/u)**2
        deriv.positive()
        (Q(1,2)-deriv).positive()
    (F(I(5))-5).positive()
    (Q('5.84')-F(I('5.84'))).positive()
    # Two independent one-sided searches. Uncertain sign is safe on either side.
    bounds=[]
    for left_bound in (True,False):
        left,right=Q(5),Q('5.84')
        for _ in range(112):
            mid=(left+right)/2
            res=F(I(mid))-mid
            move_left = res.lo>0 if left_bound else res.hi>=0
            if move_left:
                left=mid
            else:
                right=mid
        bounds.append(left if left_bound else right)
    V=I(*bounds)
    T=(2*b*j-Q(2,3)*(2*c*(1+1/V)).sqrt()).sqrt()
    rt=I(2).sqrt()
    P=2/(9*T**2)+2*rt*T/3
    residual=j-P
    print('c',c.show(),'V',V.show(),'T',T.show(),'residual*1e19',(10**19*residual).show())
    if endpoint:
        res=10**19*residual
        if c.lo==low:
            assert -31485 < res.lo <= res.hi < -31484
        else:
            assert 2562 < res.lo <= res.hi < 2563
        return
    derivative=-4/(9*T**3)+2*rt/3
    tangent=-1-derivative*(c-2*b)/T
    qder=2-3*(1+2/V)*Z(V)-2/L
    print('tangent slope',tangent.show(),'quartic derivative lower',qder.show())
    for test in (3*b-c,V-L/2,qder-Q('.09'),-derivative,-Q('.7')-tangent,
                 2/(9*(c**2/2-4*c.sqrt()/3))-c,j/b-Q('1.36'),9*b*j/2-1/b):
        test.positive()
    def density(k,g,y,u):
        R=1/(3*k*b)
        a=(k*g/3+R)/y
        joint=a+R/u
        for test in (b-R/u,Q(15,4)-1/k**3,36*k/25-a,25*k/12-joint):
            test.positive()
        return a,joint
    for w in partition(Q(1),Q('1.36'),36):
        k=2*(1+1/w)/(3*b*j)
        g=3*j/(2*k)
        density(k,g,1,w)
        for test in (g-1,1+1/w-Q(6,5)):
            test.positive()
    u=I('1.36')
    for row in START:
        v,k,h,ge,gc=map(I,row)
        for test in (h-1,u-h,v-u,ge-v,gc-h):
            test.positive()
        for g,y,debit in ((ge,h,v+h),(gc,1,h)):
            a,joint=density(k,g,y,u)
            for test in (j-joint,(2*g-debit)*b-joint,g*b*k**2-Q(6,5),3*y-g,8*b*y-2*a):
                test.positive()
        u=v
    for u in partition(Q(5),Q('5.84'),40):
        z=Z(u)
        k=1/(3*b*j*z)
        h=Q(6,5)*L*z**2
        v=F(u)
        for test in (h-1,u-h,h*b-j,(v-h)*b-j,v*b*k**2-Q(6,5)):
            test.positive()
        for g,y in ((v,h),(h,1)):
            a,_=density(k,g,y,u)
            (3*y-g).positive()
            (8*b*y-2*a).positive()
    # Zero-slack old field, using the final cutoff V and width T.
    k=(2*(1+1/V)/c).sqrt()
    H=3*k*T**2/4
    x=Q('.64')*H
    R=1/(3*k*b)
    g=(b+R*(1+2*H+1/V))/(2*b-k/3)
    near=k*g/3+R*(1+2*H)
    far=k*Q('.51')/(3*Q('.32'))
    top=k/(3*Q('.64'))
    for test in (g-1,b-R/V,15-33*x,15*(1-H)-33*x,
                 15*(1+2*H+g*b*k**2)-33,Q(15,4)-(1+2*H)/k**3,
                 Q(1,2)-H,2*H-3*x,H-Q('.51')*x,
                 Q('.32')*(g+(1+2*H)/(k**2*b))-Q('.51'),
                 (2*g-1)*b-R*(1+Q('.51')*x),P-rt*T):
        test.positive()
    for a,rat,extra in ((near,R/V,0),(far,R*(1+Q('.51')*x),Q('2.01')*(2*Q('.32')*x/(3*k)).sqrt()),
                        (top,R,rt*(2*x/(3*k)).sqrt())):
        for test in (36*k/25-a,25*k/12-a-rat,low-b-a-extra):
            test.positive()
    for val in (b+far+R*(1+Q('.51')*x),b+top+R,2*b,35*b/17):
        (low-val).positive()
    # Shape draws tend to the private price as m tends to infinity.
    (P-rt*T).positive()

def coarse_exclusion():
    c,a,U=map(I,('1.95539','.823901486','5.8362'))
    j=c-a
    L=9*a*j**2
    s=1/U
    e=1/(Q(11,5)+s)
    quartic=L**2*e**2*(1-s*e)*(1-(1+s)*e)-L*e**2
    t=(2*a*j-Q(2,3)*(2*c*(1+s)).sqrt()).sqrt()
    deriv=-4/(9*t**3)+2*I(2).sqrt()/3
    offset=j-2/(9*t**2)-2*I(2).sqrt()*t/3
    slope=-1-deriv*(c-2*a)/t
    for test in (c/2-a,4*c-9*a**2*j**2,3*a-c,U-L/2,2-3*(1+2*s)*e-2/L-Q('.09'),
                 Q('5.83601')-quartic,-Q('.00001')-offset,-Q('.7')-slope,-deriv):
        test.positive()
    print('coarse quartic endpoint',quartic.show(),'intercept',offset.show(),'slope',slope.show())

if __name__=='__main__':
    coarse_exclusion()
    verify(I(low),True)
    verify(I(high),True)
    verify(I(low,high))
