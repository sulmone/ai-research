\\ Negative control for the L = 16 membership test (analogue of [INT-8] section 4).
\\ g(T) = prod_{j=0}^{N-1} (T - j) / 2^K0, K0 = least local content over the grid disks; g is locally integral, but its
\\ leading coefficient has valuation -K0 < -L v2(C'(0)) = -416, while every column polynomial has v2(lead) >= -416.
read("colmember.gp");
{
  my(a=4, E=256, ctx=setup(a,E), L=ctx[1], al=ctx[2], J=ctx[3], mod=ctx[5], N=L*(2*L-1), n=N+1, Hs=List(), H, K0=10^9, v=List(), g, y);
  for(k=0, 15, listput(Hs, read(Str("out/chunks/H_a4_E256_k", if(k<10,"0",""), k, ".gp"))));
  H = mathnfmodid(matconcat(Vec(Hs)), 2^E);
  for(ti=1, 2*L, my(t=ti-1-L, c=sum(j=0, N-1, if(t==j, a+1, min(valuation(t-j,2), a+1)))); K0 = min(K0, c));
  printf("K0 = least local content of prod_{j<N}(T-j) on the disks t+%d z: %d (> 416 = L v2 C'(0)? %d)\n", al, K0, K0 > 416);
  listput(v, if(0, 0, prod(j=0, N-1, -j) / 2^K0));
  for(ti=1, 2*L, my(t=ti-1-L); if(t==0, next);
    g = prod(j=0, N-1, (t - j + al*'z) + O('z^J)) / 2^K0;
    for(jj=0, J-1, my(x=polcoeff(g,jj)); if(x!=0 && valuation(x,2)<0, error("control not locally integral")); listput(v, lift(Mod(numerator(x),mod)*Mod(denominator(x),mod)^-1))));
  y = matsolve(H, Vec(v)~);
  printf("negative control g: %s (min v2 of coordinates %d)\n", if(vecmin(apply(x->-valuation(denominator(x),2), y))>=0, "IN (test is broken)", "NOT in (as it must be)"), vecmin(apply(x->-valuation(denominator(x),2), y)));
  v = Vec(v); v[1] = 0; \\ F(0) coordinate of g is 0 anyway since g(0)=0
  for(s=1, 10, my(w = 2^(K0-416+s-1)*Vec(v)~); y = matsolve(H, w); if(vecmin(apply(x->-valuation(denominator(x),2), y))>=0, printf("positive control: 2^%d * g is IN\n", K0-416+s-1); break));
}
\q
