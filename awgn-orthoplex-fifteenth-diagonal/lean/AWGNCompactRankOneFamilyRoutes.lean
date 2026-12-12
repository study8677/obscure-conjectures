import AWGNFixedOneNormalLine
import AWGNRankOneMacroDynamicEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_pos le_of_lt)

set_option maxHeartbeats 4500000 in
theorem compact_rank_one_family_routes {a : Type} {d : Nat}
    (U P : Nat→a→Fin d→R) (K : R) (w : Nat→a→R) (W c : a→R)
    (x : Fin d→R) (xp : 0<dot x x)
    (wp : ∀ t i,0<w t i) (W0 : ∀ i,0≤W i)
    (Wz : ∀ i,W i=0→c i≠0)
    (wL : ∀ i,RealConverges (fun t=>w t i) (W i))
    (PL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (c i*x j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    ((∀ i,0<W i) ∧ ∀ i j,i≠j→RealConverges (fun t=>dot (U t i) (U t j))
      (dot x x*(c i/W i)*(c j/W j))) ∨
    (∃ b,W b=0 ∧ (∀ i,i≠b→0<W i) ∧
       ∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    (∃ i j,i≠j ∧ W i=0 ∧ W j=0 ∧ c i*c j<0 ∧
       ∀ l,l≠i→l≠j→0<W l ∧ c l=0) := by
  classical
  have pol i j (ne : i≠j) (z : W i=0) : c i*c j≤0 := by
    have H := normalized_relative_pair_score_nonpositive (fun t=>dot (U t i) (U t j))
      (fun t=>P t i) (fun t=>P t j) (fun t=>w t i) (fun t=>w t j) K (W i) (W j)
      (fun l=>c i*x l) (fun l=>c j*x l) (rel i j ne)
      (fun t=>le_of_lt (wp t i)) (fun t=>le_of_lt (wp t j)) (wL i) (wL j)
      (by rw [z,AwgnFieldToolkit.zero_mul]) (PL i) (PL j)
    rw [line_dot_product] at H
    by_cases bad : c i*c j≤0
    · exact bad
    · have B := mul_pos xp (show 0<c i*c j by grind only)
      grind only
  have scores i j (ne : i≠j) (ip : 0<W i) (jp : 0<W j) :
      RealConverges (fun t=>dot (U t i) (U t j)) (dot x x*(c i/W i)*(c j/W j)) := by
    have recover (k : a) (kp : 0<W k) l :
        RealConverges (fun t=>P t k l) ((c k/W k)*x l) := by
      have H := recovery_limit_when_weight_positive _ _ _ _ kp (wL k) (PL k l)
      have E : c k*x l/W k=(c k/W k)*x l := by grind only
      rwa [E] at H
    have T := limit_dot _ _ _ _ (recover i ip) (recover j jp)
    rw [line_dot_product] at T
    exact relative_score_tail_limit (rel i j ne) T
  by_cases A : ∀ i,0<W i
  · exact Or.inl ⟨A,fun i j ne=>scores i j ne (A i) (A j)⟩
  have nz : ∃ b,W b=0 := by
    by_cases B : ∃ b,W b=0
    · exact B
    · exact False.elim (A (fun i=>by have P:=W0 i;have Q : W i≠0 := fun E=>B ⟨i,E⟩;grind only))
  obtain ⟨b,bz⟩ := nz
  by_cases C : ∃ j,j≠b ∧ W j=0
  · obtain ⟨j,jb,jz⟩ := C
    have bp := Wz b bz
    have jp := Wz j jz
    have neg := pol b j (Ne.symm jb) bz
    have ns : c b*c j≠0 := by
      intro H
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) bp
      have Cancel := congrArg (fun z:R=>z*(1/c b)) H
      grind only
    refine Or.inr (Or.inr ⟨b,j,Ne.symm jb,bz,jz,by grind only,?_⟩)
    intro l lb lj
    have P := pol b l (Ne.symm lb) bz
    have Q := pol j l (Ne.symm lj) jz
    have lz : c l=0 := by
      by_cases bl : 0<c b
      · have cj : 0< -c j := by
          by_cases J : c j≤0
          · grind only
          · have H := mul_pos bl (show 0<c j by grind only)
            grind only
        by_cases cl : 0<c l
        · have H := mul_pos bl cl
          grind only
        · by_cases Z : c l=0
          · exact Z
          · have H := mul_pos cj (show 0< -c l by grind only)
            grind only
      · have cb : 0< -c b := by grind only
        have cj : 0<c j := by
          by_cases J : c j<0
          · have H := mul_pos cb (show 0< -c j by grind only)
            grind only
          · grind only
        by_cases cl : 0<c l
        · have H := mul_pos cj cl
          grind only
        · by_cases Z : c l=0
          · exact Z
          · have H := mul_pos cb (show 0< -c l by grind only)
            grind only
    refine ⟨?_,lz⟩
    have Q : W l≠0 := fun h=>Wz l h lz
    have V := W0 l
    grind only
  · have B i (ne : i≠b) : 0<W i := by
      have P := W0 i
      have v : W i≠0 := fun h=>C ⟨i,ne,h⟩
      grind only
    refine Or.inr (Or.inl ⟨b,bz,B,fun i j ib jb ij=>⟨_,?_,scores i j ij (B i ib) (B j jb)⟩⟩)
    have p := pol b i (Ne.symm ib) bz
    have q := pol b j (Ne.symm jb) bz
    have nz := Wz b bz
    have hasign : (0≤c i ∧ 0≤c j) ∨ (c i≤0 ∧ c j≤0) := by
      by_cases bp : 0<c b
      · right
        constructor
        · by_cases h : c i≤0
          · exact h
          · have H := mul_pos bp (show 0<c i by grind only)
            grind only
        · by_cases h : c j≤0
          · exact h
          · have H := mul_pos bp (show 0<c j by grind only)
            grind only
      · left
        have bp' : 0< -c b := by grind only
        constructor
        · by_cases h : 0≤c i
          · exact h
          · have H := mul_pos bp' (show 0< -c i by grind only)
            grind only
        · by_cases h : 0≤c j
          · exact h
          · have H := mul_pos bp' (show 0< -c j by grind only)
            grind only
    have di := inverse_positive_of_positive _ (B i ib)
    have dj := inverse_positive_of_positive _ (B j jb)
    rcases hasign with ⟨hi,hj⟩|⟨hi,hj⟩
    · have H := AwgnFieldToolkit.mul_nonneg hi (le_of_lt di)
      have J := AwgnFieldToolkit.mul_nonneg hj (le_of_lt dj)
      exact AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (le_of_lt xp)
        (by grind only)) (by grind only)
    · have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -c i by grind only) (le_of_lt di)
      have J := AwgnFieldToolkit.mul_nonneg (show 0≤ -c j by grind only) (le_of_lt dj)
      have U : 0≤ -(c i/W i) := by grind only
      have V : 0≤ -(c j/W j) := by grind only
      have T := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (le_of_lt xp) U) V
      grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
