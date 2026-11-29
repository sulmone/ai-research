import sys, importlib.util
spec = importlib.util.spec_from_file_location('toy', sys.argv[1]); toy = importlib.util.module_from_spec(spec)
sys.argv = [sys.argv[1], sys.argv[2]]; spec.loader.exec_module(toy)
for X, Y in [(60, 10), (120, 20), (250, 30), (400, 50), (700, 70)]:
    r = toy.run(X, Y, J=3, Bo=30, Ba=400, Br=1200, Pmax=3600, nprivate=150, draws_mult=(2, 5))
    print(r, flush=True)
