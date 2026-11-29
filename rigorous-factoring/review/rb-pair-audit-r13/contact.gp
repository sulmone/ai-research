\\ Exact projection of the critical locus. x has higher variable priority than c.
check(t,s)=if(!t,error(s));
lo=2017895735481803/10^15; hi=lo+1/10^15;
xl=83/100; xr=85/100; a=84105578/10^8; e=a+1/10^8;
j=4/(9*x^2)+2*x/3; b=c-j; h=2*b*j-x^2/2;
A=9*b*j^2/2; d=j/b; y=9*h^2/(8*c);
G=(y-1)*(d*y-A)+y;
p=numerator(G); q=denominator(G);
proj=polresultant(p,deriv(p,x),x);
print("Numerator degrees x,c: ",[poldegree(p,x),poldegree(p,c)]);
facts=factor(proj); print("Resultant factors [degree,multiplicity,roots in budget interval]:");
for(i=1,matsize(facts)[1],f=facts[i,1]; print([poldegree(f),facts[i,2],polsturm(f,lo,hi)]))
print("Critical budgets in strip = ",polsturm(proj/gcd(proj,deriv(proj,c)),lo,hi));
for(i=0,1,v=if(i,hi,lo); pc=subst(p,c,v); print("Roots of G across x-strip at budget ",v,": ",polsturm(pc,xl,xr)); print("sign at left and interior: ",[sign(subst(subst(G,c,v),x,xl)),sign(subst(subst(G,c,v),x,841055785391258/10^15))]))

\\ Map the positive quadrant to the interior of a rectangle by two Mobius maps.
\\ After denominators are cleared their signs are constant on the quadrant.
mapbox(p,t,l,r)={
  my(n=poldegree(p,t), left=l+r*t, right=1+t);
  return(sum(i=0,n,polcoef(p,i,t)*left^i*right^(n-i)))
};
positive(f,u,v,cl,ch)={
  my(pol, coeff, sgn);
  for(part=1,2,
    pol=if(part==1,numerator(f),denominator(f));
    pol=mapbox(mapbox(pol,x,u,v),c,cl,ch);
    sgn=sign(subst(subst(pol,x,1),c,1)); pol*=sgn;
    for(i=0,poldegree(pol,x), coeff=polcoef(pol,i,x);
      for(k=0,poldegree(coeff,c), if(polcoef(coeff,k,c)<0,return(0)))
    );
    if(polcoef(polcoef(pol,0,x),0,c)<=0,return(0))
  );
  return(vecmin(vector(4,i,subst(subst(f,x,if(i<3,u,v)),c,if(i%2,cl,ch))))>0)
};
tests=[deriv(deriv(G,x),x)-10,-deriv(G,c)-5,h,y-1,2-y,A/2-d-1];
for(i=1,#tests,check(positive(tests[i],xl,xr,lo,hi),"rectangle sign failed"));
print("Coefficient sign checks across the whole rectangle: curvature > 10, budget slope < -5, D > 0, 1 < Y < 2, F(1) > 1.");
for(i=1,2,edge=if(i==1,a,e); v=subst(deriv(G,x),x,edge); check(polsturm(numerator(v),lo,hi)==0 && polsturm(denominator(v),lo,hi)==0,"edge"); check(sign(subst(v,c,lo))==if(i==1,-1,1),"edge sign"));
check(polsturm(facts[2,1],lo,hi)==1 && poldegree(facts[2,1])==75,"contact degree");
check(polsturm(subst(p,c,lo),xl,xr)==0 && subst(subst(G,c,lo),x,xl)>0,"lower");
check(subst(subst(G,c,hi),x,841055785391258/10^15)<0,"upper");
print("G_x has opposite signs at the two narrow endpoints for every allowed budget.");
tlo=lo; thi=hi; pf=facts[2,1]; sl=sign(subst(pf,c,tlo));
for(i=1,64,mid=(tlo+thi)/2; if(sign(subst(pf,c,mid))==sl,tlo=mid,thi=mid));
scale=10^30; lower=floor(scale*tlo); upper=ceil(scale*thi);
check(upper-lower==1 && polsturm(pf,lower/scale,upper/scale)==1,"narrow degree-75 root");
print("Degree-75 root bracket, numerators over 10^30: ",[lower,upper]);
print("All contact checks passed.");
quit
