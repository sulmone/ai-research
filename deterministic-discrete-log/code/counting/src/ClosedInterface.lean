import OnlyClosed33
import Theorems.Thm_DetDLP_proposition_3_3_from_appendix_d
import Theorems.Thm_DetDLP_theorem_3_1_from_theorem_2_2

open DetDLP

-- Verify that restricting the hypothesis preserves the four published conclusions.
example (h : OpenAIAppendixDPremise) : type_of% (lemma_5_2_from_appendix_d h) :=
  review_lemma_5_2_from_closed h.closed_schedule_contraction

example (h : OpenAIAppendixDPremise) : type_of% (theorem_2_2_from_appendix_d h) :=
  review_theorem_2_2_from_closed h.closed_schedule_contraction

example (h : OpenAIAppendixDPremise) : type_of% (proposition_2_6_from_appendix_d h) :=
  review_proposition_2_6_from_closed h.closed_schedule_contraction

example (h : OpenAIAppendixDPremise) : type_of% (proposition_3_3_from_appendix_d h) :=
  review_proposition_3_3_from_closed h.closed_schedule_contraction

theorem DetDLP.review_stage1_from_closed (h : AppendixD4.Closed) :
    type_of% (theorem_3_1_from_theorem_2_2 (review_theorem_2_2_from_closed h)) :=
  theorem_3_1_from_theorem_2_2 (review_theorem_2_2_from_closed h)
#print axioms DetDLP.review_stage1_from_closed
