import Bounds
open Ledger Bounds
namespace Contact13AnchorLow
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def c : I := (pt (2017895735481803/1000000000000000))
def x : I := (pt (420527892695629/500000000000000))
def j : I := (((pt (4)) / (((pt (9)) * x) * x)) + (((pt (2)) * x) / (pt (3))))
def b : I := (c - j)
def jp : I := (((pt (2)) / (pt (3))) - ((pt (8)) / ((((pt (9)) * x) * x) * x)))
def jpp : I := ((pt (8)) / (((((pt (3)) * x) * x) * x) * x))
def height : I := ((((pt (2)) * b) * j) - ((x * x) / (pt (2))))
def hp : I := ((((pt (2)) * (b - j)) * jp) - x)
def hpp : I := (((((pt (2)) * (b - j)) * jpp) - (((pt (4)) * jp) * jp)) - (pt (1)))
def y : I := ((((pt (9)) * height) * height) / ((pt (8)) * c))
def yp : I := ((((pt (9)) * height) * hp) / ((pt (4)) * c))
def ypp : I := (((pt (9)) * ((hp * hp) + (height * hpp))) / ((pt (4)) * c))
def d : I := (j / b)
def dp : I := ((c * jp) / (b * b))
def dpp : I := ((c * (jpp + ((((pt (2)) * jp) * jp) / b))) / (b * b))
def a : I := (((((pt (9)) * b) * j) * j) / (pt (2)))
def ap : I := (((((pt (9)) * (((pt (2)) * b) - j)) * j) * jp) / (pt (2)))
def app : I := (((pt (9)) * ((((((pt (2)) * b) - j) * j) * jpp) + (((((pt (2)) * b) - ((pt (4)) * j)) * jp) * jp))) / (pt (2)))
def gy : I := ((((((pt (2)) * y) - (pt (1))) * d) - a) + (pt (1)))
def g : I := (((y - (pt (1))) * ((d * y) - a)) + y)
def gx : I := ((gy * yp) + ((y - (pt (1))) * ((dp * y) - ap)))
def gxx : I := ((((gy * ypp) + ((((pt (2)) * d) * yp) * yp)) + (((pt (2)) * yp) * (((((pt (2)) * y) - (pt (1))) * dp) - ap))) + ((y - (pt (1))) * ((dpp * y) - app)))
def yc : I := ((((pt (9)) * height) * ((((pt (4)) * c) * j) - height)) / (((pt (8)) * c) * c))
def gc : I := ((gy * yc) + ((y - (pt (1))) * ((((-j) * y) / (b * b)) - ((((pt (9)) * j) * j) / (pt (2))))))
theorem contactSign :
  (pt (0)).ok = true ∧
  (g - ((gx * gx) / (pt (20)))).ok = true ∧
  (pt (0)).hi < (g - ((gx * gx) / (pt (20)))).lo := by decide +kernel
#print axioms contactSign
end Contact13AnchorLow
