import Curvature
open Ledger Cover
namespace CurvatureCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def s0c0 : List (Cell Unit) := [
⟨4151/5000, ()⟩,
⟨519/625, ()⟩,
⟨4153/5000, ()⟩,
⟨2077/2500, ()⟩,
⟨831/1000, ()⟩,
⟨1039/1250, ()⟩,
⟨4157/5000, ()⟩,
⟨2079/2500, ()⟩,
⟨4159/5000, ()⟩,
⟨104/125, ()⟩,
⟨4161/5000, ()⟩,
⟨2081/2500, ()⟩,
⟨4163/5000, ()⟩,
⟨1041/1250, ()⟩,
⟨833/1000, ()⟩,
⟨2083/2500, ()⟩,
⟨4167/5000, ()⟩,
⟨521/625, ()⟩,
⟨4169/5000, ()⟩,
⟨417/500, ()⟩]
theorem check_s0c0 : Covered (Curvature.tests) (83/100) (417/500) :=
  of_check (cells := s0c0) (by decide +kernel) (by decide +kernel)
def s0c1 : List (Cell Unit) := [
⟨4171/5000, ()⟩,
⟨1043/1250, ()⟩,
⟨4173/5000, ()⟩,
⟨2087/2500, ()⟩,
⟨167/200, ()⟩,
⟨522/625, ()⟩,
⟨4177/5000, ()⟩,
⟨2089/2500, ()⟩,
⟨4179/5000, ()⟩,
⟨209/250, ()⟩,
⟨4181/5000, ()⟩,
⟨2091/2500, ()⟩,
⟨4183/5000, ()⟩,
⟨523/625, ()⟩,
⟨837/1000, ()⟩,
⟨2093/2500, ()⟩,
⟨4187/5000, ()⟩,
⟨1047/1250, ()⟩,
⟨4189/5000, ()⟩,
⟨419/500, ()⟩]
theorem check_s0c1 : Covered (Curvature.tests) (417/500) (419/500) :=
  of_check (cells := s0c1) (by decide +kernel) (by decide +kernel)
def s0c2 : List (Cell Unit) := [
⟨4191/5000, ()⟩,
⟨524/625, ()⟩,
⟨4193/5000, ()⟩,
⟨2097/2500, ()⟩,
⟨839/1000, ()⟩,
⟨1049/1250, ()⟩,
⟨4197/5000, ()⟩,
⟨2099/2500, ()⟩,
⟨4199/5000, ()⟩,
⟨21/25, ()⟩,
⟨4201/5000, ()⟩,
⟨2101/2500, ()⟩,
⟨4203/5000, ()⟩,
⟨1051/1250, ()⟩,
⟨841/1000, ()⟩,
⟨2103/2500, ()⟩,
⟨4207/5000, ()⟩,
⟨526/625, ()⟩,
⟨4209/5000, ()⟩,
⟨421/500, ()⟩]
theorem check_s0c2 : Covered (Curvature.tests) (419/500) (421/500) :=
  of_check (cells := s0c2) (by decide +kernel) (by decide +kernel)
def s0c3 : List (Cell Unit) := [
⟨4211/5000, ()⟩,
⟨1053/1250, ()⟩,
⟨4213/5000, ()⟩,
⟨2107/2500, ()⟩,
⟨843/1000, ()⟩,
⟨527/625, ()⟩,
⟨4217/5000, ()⟩,
⟨2109/2500, ()⟩,
⟨4219/5000, ()⟩,
⟨211/250, ()⟩,
⟨4221/5000, ()⟩,
⟨2111/2500, ()⟩,
⟨4223/5000, ()⟩,
⟨528/625, ()⟩,
⟨169/200, ()⟩,
⟨2113/2500, ()⟩,
⟨4227/5000, ()⟩,
⟨1057/1250, ()⟩,
⟨4229/5000, ()⟩,
⟨423/500, ()⟩]
theorem check_s0c3 : Covered (Curvature.tests) (421/500) (423/500) :=
  of_check (cells := s0c3) (by decide +kernel) (by decide +kernel)
def s0c4 : List (Cell Unit) := [
⟨4231/5000, ()⟩,
⟨529/625, ()⟩,
⟨4233/5000, ()⟩,
⟨2117/2500, ()⟩,
⟨847/1000, ()⟩,
⟨1059/1250, ()⟩,
⟨4237/5000, ()⟩,
⟨2119/2500, ()⟩,
⟨4239/5000, ()⟩,
⟨106/125, ()⟩,
⟨4241/5000, ()⟩,
⟨2121/2500, ()⟩,
⟨4243/5000, ()⟩,
⟨1061/1250, ()⟩,
⟨849/1000, ()⟩,
⟨2123/2500, ()⟩,
⟨4247/5000, ()⟩,
⟨531/625, ()⟩,
⟨4249/5000, ()⟩,
⟨17/20, ()⟩]
theorem check_s0c4 : Covered (Curvature.tests) (423/500) (17/20) :=
  of_check (cells := s0c4) (by decide +kernel) (by decide +kernel)
theorem join5 : Covered (Curvature.tests) (83/100) (419/500) := join check_s0c0 check_s0c1
theorem join6 : Covered (Curvature.tests) (419/500) (423/500) := join check_s0c2 check_s0c3
theorem join7 : Covered (Curvature.tests) (83/100) (423/500) := join join5 join6
theorem join8 : Covered (Curvature.tests) (83/100) (17/20) := join join7 check_s0c4
theorem finiteCover1 : Covered (Curvature.tests) (83/100) (17/20) := join8
#print axioms check_s0c0
#print axioms check_s0c1
#print axioms check_s0c2
#print axioms check_s0c3
#print axioms check_s0c4
#print axioms join5
#print axioms join6
#print axioms join7
#print axioms join8
#print axioms finiteCover1
end CurvatureCover
