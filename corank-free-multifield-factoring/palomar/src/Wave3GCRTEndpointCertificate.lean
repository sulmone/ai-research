module

public import PrivateChronologicalPlan
import all KalaiCompositeHalving

@[expose] public section

/-! The CRT comparison needs the public squared-norm certificate,
an even marked private selection, and its physical absolute slots. -/
noncomputable section

namespace Wave3GCRTEndpointCertificate

open Finset
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronological PrivateChronologicalScalars
open PrivateChronologicalAdaptive (Verified endPair)
open scoped Classical BigOperators
open private RowReduction.same prodRoot_square from KalaiCompositeHalving
open KalaiCompositeHalving (prodRoot)

set_option maxRecDepth 35000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {S : Type} [Fintype S]
variable {ends : Fin raw→Classes u v}

abbrev Fibre (start : Classes u v) (ends : Fin raw→Classes u v) :=
  RawFibre (canonical start) (canonical ∘ ends)

structure Certificate (ends : Fin raw→Classes u v) (S : Type) [Fintype S] where
  source : S ↪ Fin raw
  visited : Finset (Fin raw)
  covered : ∀ i, source i∈visited
  mark : S
  parity : Even (Fintype.card S)
  publicRoot : A u v
  normSquare : publicRoot^2=∏ i : S, ((canonical (ends (source i))).norm : A u v)

variable (C : Certificate ends S)

theorem certificate_units (start : Classes u v) (t : Fibre start ends)
    (good : ¬blocked start ends C.visited t) :
    IsUnit ((canonical start).norm : A u v) ∧
      ∀ i : S, IsUnit ((canonical (ends (C.source i))).norm : A u v) ∧
        IsUnit ((canonical (t (C.source i)).val).norm : A u v) := by
  refine ⟨?_,fun i=>⟨?_,?_⟩⟩
  · by_contra h
    exact good (.inl h)
  · by_contra h
    exact good (.inr ⟨_,C.covered i,.inr h⟩)
  · by_contra h
    exact good (.inr ⟨_,C.covered i,.inl h⟩)

def absoluteSlot (i : S) : ℕ := (C.source i).val

def rowValue (start : Classes u v) (t : Fibre start ends)
    (good : ¬blocked start ends C.visited t) (i : S) :
    RowReduction (canonical start) (canonical (ends (C.source i))) (t (C.source i)).val :=
  let unit := certificate_units C start t good
  Classical.choice (reduction_nonempty _ _ (t (C.source i)) unit.1 (unit.2 i).1 (unit.2 i).2)

theorem archive_fold (start : Classes u v) (t : Fibre start ends)
    (good : ¬blocked start ends C.visited t)
    (selected : List ℕ) (rows : List (ℕ×PrivateChronological.Row (u*v)))
    (ordered : selected.Pairwise (·<·)) (sorted : (rows.map Prod.fst).Pairwise (·<·))
    (literally : ∀ a,a∈selected ↔ ∃ i : S,absoluteSlot C i=a)
    (seen : ∀ i : S,(C.source i).val∈rows.map Prod.fst)
    (correct : ∀ p∈rows,∃ i : Fin raw,i.val=p.1 ∧
      Verified (canonPair start) (canonPair (t i).val) p.2) :
    ∃ z : A u v,scalarFold (canonPair start).a selected rows=some z ∧
      sameSign z (compareValue C.source (blocked start ends C.visited) (rowValue C start) t) ∧
      z^2=C.publicRoot^2 := by
  let slot := absoluteSlot C
  let ref (a : ℕ) : A u v := if h : ∃ i : S,slot i=a then (rowValue C start t good h.choose).value else 0
  have inject : Function.Injective slot := fun _ _ h=>C.source.injective (Fin.ext h)
  have refEq (i : S) : ref (slot i)=(rowValue C start t good i).value := by
    have ex : ∃ x : S,slot x=slot i := ⟨i,rfl⟩
    change (if h : ∃ x : S,slot x=slot i then
      (rowValue C start t good h.choose).value else 0)=(rowValue C start t good i).value
    rw [dite_eq_left ex,inject ex.choose_spec]
  have read : ∀ a∈selected,∃ row,(a,row)∈rows := by
    intro a ha
    obtain ⟨i,rfl⟩ := (literally a).mp ha
    obtain ⟨p,hp,hkey⟩ := List.mem_map.mp (seen i)
    exact ⟨p.2,by convert hp using 1; exact Prod.ext hkey.symm rfl⟩
  have signs : ∀ p∈rows,p.1∈selected→sameSign p.2.scalar (ref p.1) := by
    intro p hp hsel
    obtain ⟨i,hi⟩ := (literally p.1).mp hsel
    obtain ⟨j,hj,hv⟩ := correct p hp
    have jeq : j=C.source i := Fin.ext (hj.trans hi.symm)
    subst j
    rw [←hi,refEq]
    have endEq : endPair (canonPair start) (canonPair (t (C.source i)).val)=
        canonPair (ends (C.source i)) := by
      unfold endPair
      rw [canonPair_class,canonPair_class]
      exact congrArg canonPair (by
        simpa only [Function.comp_apply,canonical_represents] using (t (C.source i)).property)
    have valid : ∃ r : RowReduction (canonical start) (canonical (ends (C.source i)))
        (t (C.source i)).val,r.value=p.2.scalar := by
      have hlocal : ∃ r : RowReduction (normRep (canonPair start))
          (normRep (endPair (canonPair start) (canonPair (t (C.source i)).val)))
          (canonPair (t (C.source i)).val).classOf, r.value=p.2.scalar := by
        obtain ⟨r,_,hr⟩ := hv.2.2
        exact ⟨r,hr⟩
      rw [endEq,canonPair_class] at hlocal
      exact hlocal
    obtain ⟨r,hr⟩ := valid
    rw [←hr]
    have neg := orderNegative (u:=u) (v:=v)
    have large : (4:ℤ)<(u:ℤ)*(v:ℤ) := by exact_mod_cast KalaiCompositeRow.large (u:=u) (v:=v)
    exact RowReduction.same (by change orderDisc u v≤-2; unfold orderDisc; nlinarith only [large,neg])
      (rowValue C start t good i) r rfl
  obtain ⟨z,hz,sign⟩ := scalarFold_sign ordered sorted read ref signs
  have elements : selected.toFinset=Finset.univ.image slot := by
    ext a
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and,literally]; rfl
  have nodup : selected.Nodup := List.Pairwise.imp (fun h=>Nat.ne_of_lt h) ordered
  have length : selected.length=Fintype.card S := by
    rw [←List.toFinset_card_of_nodup nodup,elements,Finset.card_image_of_injective _ inject,Finset.card_univ]
  have product : (selected.map ref).prod=∏ i : S,(rowValue C start t good i).value := by
    rw [←List.prod_toFinset ref nodup,elements,Finset.prod_image (fun _ _ _ _ h=>inject h)]
    exact Finset.prod_congr rfl (fun i _=>refEq i)
  have agrees : sameSign z (compareValue C.source (blocked start ends C.visited) (rowValue C start) t) := by
    rw [compareValue,dite_eq_left good,prodRoot]
    simpa only [length,product,canonPair_norm] using sign
  have square : (compareValue C.source (blocked start ends C.visited) (rowValue C start) t)^2=C.publicRoot^2 := by
    rw [compareValue,dite_eq_left good,C.normSquare]
    apply prodRoot_square _ _ _ C.parity
    intro i
    let r := rowValue C start t good i
    let I := canonical start
    let J := canonical (ends (C.source i))
    have unit := certificate_units C start t good
    have large : (4:ℤ)<(u:ℤ)*(v:ℤ) := by exact_mod_cast KalaiCompositeRow.large (u:=u) (v:=v)
    have neg : -3*(u:ℤ)*(v:ℤ)≤-2 := by nlinarith only [large]
    exact (PublicNormCongruence.square neg I.integralEq r.T.integralEq J.integralEq I.normCert
      r.T.normCert J.normCert unit.1 r.normUnit (unit.2 i).1 r.γ r.relation).symm
  refine ⟨z,hz,agrees,?_⟩
  rcases agrees with zEq|zEq <;> simpa [zEq] using square

end Wave3GCRTEndpointCertificate

#print axioms Wave3GCRTEndpointCertificate.archive_fold
