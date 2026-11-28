\\ Merge chunk HNFs of the full fixed-zero-row column module at L = 16, certify, test witnesses and monomials,
\\ then optionally add random general (row state Y, column state X) generators (the paper's Lambda_net) and retest.
read("colmember.gp");
mergetest(a, E, nch, prefix, nrows, seed) = {
  my(ctx=setup(a,E), L=ctx[1], al=ctx[2], J=ctx[3], mod=ctx[5], N=L*(2*L-1), n=N+1, Hs=List(), H, H1, d1, d2, B, y, bad);
  for(k=0, nch-1, listput(Hs, read(Str(prefix, if(k<10,"0",""), k, ".gp"))));
  my(Hc = matconcat(Vec(Hs)));
  H1 = mathnfmodid(Hc, 2^(E-64)); H = mathnfmodid(Hc, 2^E);
  d1 = sum(i=1,n,v2(H1[i,i])); d2 = sum(i=1,n,v2(H[i,i]));
  printf("full column module, all %d states: v2 det at E1=%d: %d, at E2=%d: %d -> %s; max diag exp %d; %d ms\n", 2^L, E-64, d1, E, d2,
         if(d1==d2,"CERTIFIED","NOT certified"), vecmax(vector(n,i,v2(H[i,i]))), gettime());
  testall(ctx, a, H);
  if(nrows,
    setrand(seed);
    my(cols=List()); for(k=1, nrows, listput(cols, genvec(ctx, vector(L,i,random(2)), vector(L,i,random(2)))));
    my(Mr = matconcat(apply(c->c~, Vec(cols))));
    H1 = mathnfmodid(matconcat([H, Mr]), 2^(E-64)); H = mathnfmodid(matconcat([H, Mr]), 2^E);
    d1 = sum(i=1,n,v2(H1[i,i])); d2 = sum(i=1,n,v2(H[i,i]));
    printf("plus %d random general (Y,X) generators (Lambda_net): v2 det at E1: %d, E2: %d -> %s; %d ms\n", nrows, d1, d2, if(d1==d2,"CERTIFIED","NOT certified"), gettime());
    testall(ctx, a, H));
  H;
}
testall(ctx, a, H) = {
  my(L=ctx[1], al=ctx[2], J=ctx[3], mod=ctx[5], N=L*(2*L-1), n=N+1, B, y, bad=List());
  for(u=1, a, my(c=floor(L/u), tw, yy, worst);
    while(c >= 1, tw = taper(ctx, a, u, c); if(tw[2] <= N, break); c--);
    forstep(cc = c, 1, -1,
      tw = taper(ctx, a, u, cc); yy = matsolve(H, tw[1]~); worst = vecmin(apply(x->-v2(denominator(x)), yy));
      printf("   u'=%d c=%d deg=%d: tapered witness %s (min v2 of coordinates %d)\n", u, cc, tw[2], if(worst>=0,"IN module (x) Z_(2)","NOT in"), worst);
      if(worst >= 0 || cc <= c-3, break)));
  B = matrix(n, n);
  for(k=0, N, B[1,k+1] = (k==0); my(r=2); for(ti=1,2*L, my(t=ti-1-L); if(t==0,next); for(j=0,J-1, B[r,k+1] = if(k>=j, binomial(k,j)*t^(k-j)*al^j % mod, 0); r++)));
  y = matsolve(H, B);
  for(k=1, n, if(vecmin(vector(n, i, -v2(denominator(y[i,k])))) < 0, listput(bad, k-1)));
  printf("   monomials T^k (0<=k<=%d) NOT in module (x) Z_(2): %d; first: %s\n", N, #bad, if(#bad, Vec(bad)[1..min(#bad,12)], "[]"));
}
