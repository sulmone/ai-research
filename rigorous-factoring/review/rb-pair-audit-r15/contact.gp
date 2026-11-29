\\ Eliminate b and j by subtracting four times the first squared contact equation
\\ from the third. The remaining equation is univariate in x = sqrt(2) T.
j = (4+6*x^3)/(9*x^2);
b = (32*j+9*x^4)/(72*j*x^2);
cost = b+j;
p = numerator(9*b^2*j^2-4*cost);
lo=79/100; hi=80/100;
check(test,msg)=if(!test,error(msg));
check(polsturm(p,lo,hi)==1,"Sturm count");
check(polsturm(numerator(deriv(cost)),lo,hi)==0,"cost derivative");
check(polsturm(denominator(cost),lo,hi)==0,"pole");
sl=sign(subst(p,x,lo));
for(i=1,144, mid=(lo+hi)/2; if(sign(subst(p,x,mid))==sl,lo=mid,hi=mid));
cs=[subst(cost,x,lo),subst(cost,x,hi)]; L=10^36;
cl=floor(vecmin(cs)*L)/L; cr=ceil(vecmax(cs)*L)/L;
check(cr-cl==1/L && 1996390458118005/10^15<cl && cr<1996390458118006/10^15,"bracket");
print("Primitive contact polynomial in x: ",p/content(p));
print("Sturm count on [0.79,0.80]: 1. No zero or pole of the cost derivative in the interval (cost has no poles).");
print("Enclosing numerators for c_star over 10^36: ",[cl*L,cr*L]);
quit
