read("colmerge.gp");
gettime();
H=mergetest(4, 256, 16, "out/chunks/H_a4_E256_k", 3000, 7);
write("out/chunks/H_full_a4_E256.gp", H);
\q
