\\ Is the tapered witness G_{q'} in the Z_(2)-module spanned by the fixed-zero-row column polynomials
\\   F_X(T) = prod_x (1 - (W(T)X)_x)  (one packet, length L = 2^a), and/or the general generators prod_{x in R} r_x(X)?
\\ Coordinates: F(0) and the first L jet coefficients [z^j] F(t + alpha z), 0 <= j < L, at every t != 0.
\\ This map is injective on degree <= N = L(2L-1) (1 + (2L-1)L = N+1 conditions = roots with multiplicity).
\\ Certification: H = HNF(gens + 2^E Z^n). If every Smith invariant of H is < 2^E then gens (x) Z_(2) = H (x) Z_(2)
\\ (Smith form of gens: invariants 2^{e_i}, e_i < E for all i, hence gens contains 2^E Z^n 2-adically).
\\ Membership of a target v: H^{-1} v has odd denominators only.
v2(x) = if(x==0, 10^9, valuation(x,2));
setup(a, E) = {
  my(L=2^a, al=2^(a+1), J=L, Cp0=prod(s=-L,L-1, if(s, -s, 1)), P=Map(), mod=2^E, num);
  for(ti=1, 2*L, my(t=ti-1-L); if(t==0, next);
    for(di=1, 2*L-1, my(d=di-L);
      num = 1; for(qi=1, 2*L, my(q=qi-1-L); if(q==d, next); num = (num*(t-q+al*'z)) % 'z^J);
      num = num / Cp0;
      \\ reduce to Mod(.,2^E): every coefficient must be 2-adically integral
      my(c = vector(J, j, my(x=polcoeff(num, j-1,'z)); if(x!=0 && v2(x)<0, error("nonintegral")); lift(Mod(numerator(x),mod)*Mod(denominator(x),mod)^-1)));
      mapput(P, [t,d], Polrev(c,'z))));
  [L, al, J, P, mod];
}
\\ column generator jets: X given as a 0/1 vector of length L; R = set of rows taken as r_x (others as 1 - r_x) unless gen="col"
genvec(ctx, X, Yrow) = {
  my(L=ctx[1], J=ctx[3], P=ctx[4], mod=ctx[5], v=List(), f0, pr, r);
  \\ F(0) = prod_x l_{Y_x}(X_x)
  f0 = prod(x=1, L, if(Yrow[x], X[x], 1-X[x]));
  listput(v, f0);
  for(ti=1, 2*L, my(t=ti-1-L); if(t==0, next);
    pr = Mod(1, mod) + O('z^J);
    for(x=1, L,
      r = sum(y=1, L, if(X[y], mapget(P, [t, y-x]), 0));
      if(Yrow[x], pr = pr*(r + O('z^J)), pr = pr*(1 - r + O('z^J))));
    for(j=0, J-1, listput(v, lift(polcoeff(pr, j)))));
  Vec(v);
}
\\ tapered witness G = prod_{q != 0} (1 - T/q)^{m(v2 q)}, m(i) = c*max(0, u-i)
taper(ctx, a, u, c) = {
  my(L=ctx[1], al=ctx[2], J=ctx[3], mod=ctx[5], v=List(), g, deg=0);
  listput(v, 1);
  for(ti=1, 2*L, my(t=ti-1-L); if(t==0, next);
    g = 1 + O('z^J);
    for(qi=1, 2*L, my(q=qi-1-L); if(q==0, next); my(m=c*max(0,u-valuation(q,2))); if(m, g = g*((1 - (t+al*'z)/q) + O('z^J))^m));
    for(j=0, J-1, my(x=polcoeff(g,j)); if(x!=0 && v2(x)<0, error("taper nonintegral")); listput(v, lift(Mod(numerator(x),mod)*Mod(denominator(x),mod)^-1))));
  for(qi=1, 2*L, my(q=qi-1-L); if(q, deg += c*max(0,u-valuation(q,2))));
  [Vec(v), deg];
}
run(a, E, ngen, seed, withrows) = {
  my(ctx=setup(a,E), L=ctx[1], n=1+(2*L-1)*L, cols=List(), H, snf, maxe, X, Y, Xs);
  setrand(seed);
  \\ all column states if ngen >= 2^L, else ngen random ones plus zero and one-hot states
  if(ngen >= 2^L, Xs = vector(2^L, k, binary(k-1+2^L)[2..L+1]),
     Xs = concat([vector(L,i,0)], vector(L, k, vector(L, i, i==k)));
     Xs = concat(Xs, vector(ngen, k, vector(L, i, random(2)))));
  for(k=1, #Xs, listput(cols, genvec(ctx, Xs[k], vector(L,i,0))));
  if(withrows, for(k=1, withrows, X=vector(L,i,random(2)); Y=vector(L,i,random(2)); listput(cols, genvec(ctx, X, Y))));
  my(Mx = matconcat(apply(c->c~, Vec(cols))));
  \\ certification without Smith form: Smith exponents e_i of gens over Z_2; HNF(gens + 2^E Z^n) has v2(det) = sum min(e_i, E).
  \\ If v2 det agrees at E1 = E - 64 and E2 = E, every e_i <= E1 < E, so gens (x) Z_2 contains 2^E1 Z^n and equals the E2 lattice.
  my(H1 = mathnfmodid(Mx, 2^(E-64)), d1, d2);
  H = mathnfmodid(Mx, 2^E);
  d1 = sum(i=1, n, v2(H1[i,i])); d2 = sum(i=1, n, v2(H[i,i]));
  maxe = vecmax(vector(n, i, v2(H[i,i])));
  printf("a=%d L=%d n=%d gens=%d (+%d with random rows): v2 det HNF at E1=%d: %d, at E2=%d: %d -> %s; max diagonal exponent %d; time %d ms\n", a, L, n, #Xs, withrows, E-64, d1, E, d2, if(d1==d2, "CERTIFIED (module (x) Z_2 contains 2^E1 Z^n)", "NOT certified (rank deficient or invariants > E1)"), maxe, gettime());
  my(hist=Map()); for(i=1,n, my(e=v2(H[i,i])); mapput(hist, e, if(mapisdefined(hist,e), mapget(hist,e),0)+1));
  print("   HNF diagonal exponent histogram [e, count]: ", Mat(hist));
  for(u=1, a, my(c=floor(L/u), tw, y, ok, worst);
    while(c >= 1,
      tw = taper(ctx, a, u, c);
      if(tw[2] <= L*(2*L-1), break); c--);
    y = matsolve(H, tw[1]~);
    worst = vecmin(apply(x->-v2(denominator(x)), y));
    printf("   u'=%d c=%d (floor(L/u')=%d) deg=%d: tapered witness %s (min v2 over coordinates = %d)\n", u, c, floor(L/u), tw[2], if(worst>=0, "IN module (x) Z_(2)", "NOT in module (x) Z_(2)"), worst));
  [H, maxe];
}
\\ all monomials T^k, k <= N: are they in the module (x) Z_(2)?  (INT-8's full-degree statement, at this L)
monotest(a, E, ngen, seed) = {
  my(ctx=setup(a,E), L=ctx[1], al=ctx[2], J=ctx[3], mod=ctx[5], N=L*(2*L-1), n=N+1, cols=List(), Xs, H, H1, B, y, bad=List());
  setrand(seed);
  Xs = concat([vector(L,i,0)], vector(L, k, vector(L, i, i==k)));
  Xs = concat(Xs, vector(ngen, k, vector(L, i, random(2))));
  for(k=1, #Xs, listput(cols, genvec(ctx, Xs[k], vector(L,i,0))));
  my(Mx = matconcat(apply(c->c~, Vec(cols))));
  H1 = mathnfmodid(Mx, 2^(E-64)); H = mathnfmodid(Mx, 2^E);
  my(d1 = sum(i=1, n, v2(H1[i,i])), d2 = sum(i=1, n, v2(H[i,i])));
  printf("monotest a=%d: v2 det at E1=%d: %d, E2=%d: %d -> %s\n", a, E-64, d1, E, d2, if(d1==d2,"CERTIFIED","NOT certified"));
  \\ coordinates of T^k: F(0) = [k==0]; at t != 0, [z^j] (t + al z)^k = binom(k,j) t^(k-j) al^j
  B = matrix(n, n);
  for(k=0, N,
    B[1, k+1] = (k==0);
    my(r=2); for(ti=1, 2*L, my(t=ti-1-L); if(t==0, next); for(j=0, J-1, B[r, k+1] = if(k>=j, binomial(k,j)*t^(k-j)*al^j % mod, 0); r++)));
  y = matsolve(H, B);
  for(k=1, n, if(vecmin(vector(n, i, -v2(denominator(y[i,k])))) < 0, listput(bad, k-1)));
  printf("   monomials T^k, 0<=k<=%d, NOT in module (x) Z_(2): %d of %d; first few: %s\n", N, #bad, n, Vec(bad)[1..min(#bad,10)]);
}
