"""Negative controls: remove one constraint of the faithful construction and confirm that the
wire-level test FAILS (so a pass is informative).  Usage: python3 -I mutants.py"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gadgets
from wire_test import run_config

for mut in ['no_lambda_zero', 'no_zeta_e', 'no_canon_addmod_z', 'no_case3_x']:
    gadgets.MUT.clear()
    gadgets.MUT.add(mut)
    r = run_config(5, 0, 1, 2, 11, 4, 'gated', sample_dp=50)
    print(f"{mut:20s} pass={r['pass']} chain_tensor_ok={r['chain_tensor_ok']} hash_tensor_ok={r['hash_tensor_ok']} "
          f"n_mismatch={r['n_mismatch']} detail={r['chain_tensor_detail']} first={r['mismatches'][:1]}", flush=True)
gadgets.MUT.clear()

# Two mutants pass in this one composed network (curve-specific; see README.md, "Negative controls").
# At gadget level the removed add_mod check must be caught:
from test_gadgets import check
from gadgets import BTN2, add_mod, ModP, point_add
import ec
gadgets.MUT.add('no_canon_addmod_z')
N = BTN2(); x, y, z = N.word(3), N.word(3), N.word(3); add_mod(N, x, y, z, 5)
check('mutant no_canon_addmod_z: add_mod p=5', N, [x, y, z], {(u, v, (u + v) % 5) for u in range(5) for v in range(5)})
gadgets.MUT.clear()
# no_case3_x is redundant by design: case 3 forces iota3 = 1, and validity iota3 * x3 = 0 then forces x3 = 0.
