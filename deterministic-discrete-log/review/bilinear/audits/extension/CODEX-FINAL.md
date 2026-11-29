AUDIT-PASS

Under the stated counting premises, the algorithm returns the least exponent or detects nonmembership in deterministic $2^{O(b/\sqrt{\log b})}$ bit time and polynomial space, where $b=\lceil\log_2(p^n)\rceil$.

1. **Filter and recovery — PROVED.** The field sum gives the negative hit count modulo $p$. For a positive least log $x$ and order $d$, the first occupied prefix has length at most $2x<x+d$. For $x=0$, length one suffices. This covers characteristic two, small orders and the capped final doubling.
2. **Packing — PROVED.** At most $(q-1)^2$ terms contribute. Each has coefficient mass at most $[n(p-1)]^{3b}$. The product of these bounds is smaller than the radix. The signed recursion uses exact integers and decodes only the final scalar.
3. **Network and rate — PROVED.** One product $ij$ and $O(b)$ binary edges suffice. The field coordinates enlarge local integer entries while preserving the engine's port bounds, including at $p=2,n=b$.
4. **Uniformity and space — PROVED.** The fixed schedule, logarithmic chunks and streamed entry evaluations keep signed sums and denominators polynomial in bit length.
5. **Nonmembership — PROVED.** A member's full count divides $q-1$, so its residue modulo $p$ is nonzero.
6. **Finite checks — PROVED for the tested cases.** The reruns reproduced the reported 6,292,076 unit pairs and 80,907 literal traces. Fresh tests added 528 traces. Independent brute force checked every prefix on 24 inputs in fields of sizes 63,001 and 65,536. The asymptotic bound rests on the paper argument.

Factoring $q-1$ gives order and membership. Pohlig–Hellman leaves prime-order logarithms to solve. With the same counting engine, factoring plus the earlier coordinate-selector reduction also gives the target bound. Doubling and packing give a direct factorization-free proof. [Full audit and reproduction](RESULT.md)
