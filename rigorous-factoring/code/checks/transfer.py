from fractions import Fraction as F

v,y,U=F(17,60),F(17,258),F(5,9)
lo,hi=F(4095,4096)*F(753,1000)**2/2,F(527,500)**2/2
assert lo-v==F(501113,4915200000)>0 and U-hi==F(439,4500000)>0
assert 1+v-U==F(131,180)
assert (1+F(1,32))*y-(F(1,2)-F(1,32))*(1+v-U)==-F(4511,16512)<-F(1,4)
assert 2*v-U==F(1,90) and 2*v-y==F(323,645) and 1-y==F(241,258)
Q=F(40,81)*F(51,430)
assert Q==F(68,1161)
base=F(19,20)+F(43,40)
def inside(left,right,eta,delta):
    a,b=F(left)-base-delta,F(right)-base-delta
    assert 0<a and a*a < (2+eta)**2*Q < b*b
inside('2.50902561132684','2.50902561132686',0,0)
inside('2.50914981260740','2.50914981260743',F(1,10000),F(1,10000))
w=[F(753,1000)+i*F(301,127000) for i in range(128)]
z=[x*x/2 for x in w]
a=[F(16,3)*(y-x) for x,y in zip(w,w[1:])]
last=(1-sum(x*b for x,b in zip(z,a)))/z[-1]
assert last==F(68635189114,111987276025)
print('h^2 =',Q,'; limiting row in (2.50902561132684, 2.50902561132686)')
print('fixed row in (2.50914981260740, 2.50914981260743)')
print('lower and upper margins',lo-v,U-hi,'; last weight',last)
