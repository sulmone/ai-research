import Bounds
open Ledger Bounds
namespace Curvature
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def tests (l r : Q) (_ : Unit) : Bool :=
  let c : I := (⟨2017895735481803/1000000000000000, 504473933870451/250000000000000, true⟩ : I)
  let x : I := ⟨l,r,true⟩
  let j : I := (((pt (4)) / (((pt (9)) * x) * x)) + (((pt (2)) * x) / (pt (3))))
  let b : I := (c - j)
  let jp : I := (((pt (2)) / (pt (3))) - ((pt (8)) / ((((pt (9)) * x) * x) * x)))
  let jpp : I := ((pt (8)) / (((((pt (3)) * x) * x) * x) * x))
  let height : I := ((((pt (2)) * b) * j) - ((x * x) / (pt (2))))
  let hp : I := ((((pt (2)) * (b - j)) * jp) - x)
  let hpp : I := (((((pt (2)) * (b - j)) * jpp) - (((pt (4)) * jp) * jp)) - (pt (1)))
  let y : I := ((((pt (9)) * height) * height) / ((pt (8)) * c))
  let yp : I := ((((pt (9)) * height) * hp) / ((pt (4)) * c))
  let ypp : I := (((pt (9)) * ((hp * hp) + (height * hpp))) / ((pt (4)) * c))
  let d : I := (j / b)
  let dp : I := ((c * jp) / (b * b))
  let dpp : I := ((c * (jpp + ((((pt (2)) * jp) * jp) / b))) / (b * b))
  let a : I := (((((pt (9)) * b) * j) * j) / (pt (2)))
  let ap : I := (((((pt (9)) * (((pt (2)) * b) - j)) * j) * jp) / (pt (2)))
  let app : I := (((pt (9)) * ((((((pt (2)) * b) - j) * j) * jpp) + (((((pt (2)) * b) - ((pt (4)) * j)) * jp) * jp))) / (pt (2)))
  let gy : I := ((((((pt (2)) * y) - (pt (1))) * d) - a) + (pt (1)))
  let gxx : I := ((((gy * ypp) + ((((pt (2)) * d) * yp) * yp)) + (((pt (2)) * yp) * (((((pt (2)) * y) - (pt (1))) * dp) - ap))) + ((y - (pt (1))) * ((dpp * y) - app)))
  let yc : I := ((((pt (9)) * height) * ((((pt (4)) * c) * j) - height)) / (((pt (8)) * c) * c))
  let gc : I := ((gy * yc) + ((y - (pt (1))) * ((((-j) * y) / (b * b)) - ((((pt (9)) * j) * j) / (pt (2))))))
  decide ((pt (10)).ok = true ∧
    gxx.ok = true ∧
    (pt (10)).hi < gxx.lo ∧
    gc.ok = true ∧
    (-(pt (5))).ok = true ∧
    gc.hi < (-(pt (5))).lo ∧
    (pt (0)).ok = true ∧
    height.ok = true ∧
    (pt (0)).hi < height.lo ∧
    (pt (1)).ok = true ∧
    y.ok = true ∧
    (pt (1)).hi < y.lo ∧
    (pt (2)).ok = true ∧
    y.hi < (pt (2)).lo ∧
    ((a / (pt (2))) - d).ok = true ∧
    (pt (1)).hi < ((a / (pt (2))) - d).lo)
theorem centerTest : tests (84/100) (8402/10000) () = true := by decide +kernel
#print axioms centerTest
end Curvature
