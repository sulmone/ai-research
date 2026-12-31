/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRationalSoundCm
public import BitYLocalAccess
import all BitYLocalAccess

@[expose] public section

/-! A screened field reply preserves its exact rational carrier.
Recover the original rational acceptance proof through the ordinal
and the serialized report on that carrier. -/
noncomputable section
namespace NarrowGroupedStripOriginCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field FieldTrace Batch)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid job)
open NarrowCensusFieldMountCm (entries)

set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

theorem carrier {N : ℕ} {R : Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T×T))} (checked : CertifiedPaid R bulk field i answers)
    (c : Carrier R) (found : c.tree∈entries i answers) :
    ∃ r : Report,ScreenReport.output c.rational=ScreenReport.output r ∧
      (job R bulk c.ordinal).valid=true ∧
      BandScreenCm.result (job R bulk c.ordinal).quotient r=BandCandidateArchiveCm.reply true r := by
  induction checked with
  | done => cases found
  | miss next ih =>
    apply ih
    simpa [entries] using found
  | @hit i rest rat width got valid report next ih =>
    have seen : c.tree∈entries (i+1) rest ∨ c.tree=
        .pair (num i) (.pair (BandCandidateCm.metadata bulk field R i) (ScreenReport.output rat)) := by
      simpa [entries] using found
    rcases seen with older|same
    · exact ih older
    · have ix : c.ordinal=i := BitYLocal.num_inj (congrArg T.left same)
      have rational : ScreenReport.output c.rational=ScreenReport.output rat := congrArg (fun t=>t.right.right) same
      exact ⟨rat,rational,ix.symm ▸ valid,ix.symm ▸ report⟩

theorem row {N : ℕ} {e : T} {R : Request N} {f : Field e R} {rs : List (Carrier R)}
    {ys : List T} {fair : Stream} {coins : List Bool}
    (scan : FieldTrace f rs ys fair coins) {y : T} (found : y∈ys) (live : y≠.nil) :
    ∃ r∈rs,∃ alg : Report,
      y=BandCandidateArchiveCm.row (BandCandidateCm.metadata false f.id f.request r.ordinal) r.rational alg := by
  induction scan with
  | done => cases found
  | @next r rs rows accepted alg w used later work screened covered next ih =>
    rcases List.mem_cons.mp found with same|rest
    · subst y
      cases h : accepted
      · exact (live (by simp [NarrowCensusFieldsScreenCm.reply,h])).elim
      · exact ⟨r,List.mem_cons_self,alg,by simp [NarrowCensusFieldsScreenCm.reply]⟩
    · obtain ⟨p,seen,a,eq⟩ := ih rest
      exact ⟨p,List.mem_cons_of_mem _ seen,a,eq⟩

theorem emitted {N : ℕ} {e : T} {R : Request N} {rs : List (Carrier R)}
    {fields : List (Field e R)} {groups : List (List T)} {fair : Stream} {coins : List Bool}
    (run : Batch e R rs fields groups fair coins) {y : T} (found : y∈groups.flatten) (live : y≠.nil) :
    ∃ f∈fields,∃ r∈rs,∃ alg : Report,
      y=BandCandidateArchiveCm.row (BandCandidateCm.metadata false f.id f.request r.ordinal) r.rational alg := by
  induction run with
  | done => cases found
  | @next f fs ys groups w used later front tail ih =>
    have seen : y∈ys++groups.flatten := found
    rcases List.mem_append.mp seen with current|rest
    · obtain ⟨r,mem,alg,eq⟩ := row front current live
      exact ⟨f,List.mem_cons_self,r,mem,alg,eq⟩
    · obtain ⟨f,old,r,mem,alg,eq⟩ := ih rest
      exact ⟨f,List.mem_cons_of_mem _ old,r,mem,alg,eq⟩

theorem accepted_origin {N : ℕ} {e : T} {R : Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T×T))} (checked : CertifiedPaid R bulk field i answers)
    {rs : List (Carrier R)} (stored : rs.map Carrier.tree=entries i answers)
    {fields : List (Field e R)} {groups : List (List T)} {fair : Stream} {coins : List Bool}
    (run : Batch e R rs fields groups fair coins) {y : T} (found : y∈groups.flatten) (live : y≠.nil) :
    ∃ f∈fields,∃ c∈rs,∃ alg rat : Report,
      y=BandCandidateArchiveCm.row (BandCandidateCm.metadata false f.id f.request c.ordinal) c.rational alg ∧
      (f.request.job c.ordinal).v=(R.job c.ordinal).v ∧
      ScreenReport.output c.rational=ScreenReport.output rat ∧
      (job R bulk c.ordinal).valid=true ∧
      BandScreenCm.result (job R bulk c.ordinal).quotient rat=BandCandidateArchiveCm.reply true rat := by
  obtain ⟨f,fieldMem,c,censusMem,alg,eq⟩ := emitted run found live
  have atEntry : c.tree∈entries i answers := stored ▸ List.mem_map_of_mem censusMem
  obtain ⟨rat,same,good,reported⟩ := carrier checked c atEntry
  exact ⟨f,fieldMem,c,censusMem,alg,rat,eq,NarrowCensusFieldsScreenCm.same_rank_point f _,same,good,reported⟩

end NarrowGroupedStripOriginCm

#print axioms NarrowGroupedStripOriginCm.accepted_origin
