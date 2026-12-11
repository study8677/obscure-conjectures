import AWGNTwoMacroLineRoutes
import AWGNPhysicalTwoOppositePairsScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

theorem one_sided_macro_line_coefficients {g : Type} (L c : g→R)
    (L0 : ∀ i,0≤L i) (c0 : ∀ i,c i≤0) (nz : ∀ i,L i=0→c i≠0)
    (pair : ∀ i j,i≠j→L i*L j=0→c i*c j≤0) :
    ((∀ i,0<L i) ∧ (∀ i j,0≤(c i/L i)*(c j/L j))) ∨
      ∃ i,L i=0 ∧ c i<0 ∧ ∀ j,j≠i→0<L j ∧ c j=0 := by
  classical
  by_cases all : ∀ i,0<L i
  · left
    refine ⟨all,fun i j=>?_⟩
    have neg (i : g) : 0≤ -(c i/L i) := by
      have H := div_mul_cancel (a:=c i) (show L i≠0 by have J:=all i;grind only)
      by_cases T : 0≤ -(c i/L i)
      · exact T
      · have P := mul_pos (show 0<c i/L i by grind only) (all i)
        have N := c0 i
        grind only
    have H := mul_nonneg (neg i) (neg j)
    grind only
  · right
    obtain ⟨i,ni⟩ := Classical.not_forall.mp all
    have il : L i=0 := by have H:=L0 i;grind only
    have ic : c i<0 := by have H:=c0 i;have J:=nz i il;grind only
    refine ⟨i,il,ic,fun j ne=>?_⟩
    have H := pair i j (Ne.symm ne) (by rw [il,AwgnFieldToolkit.zero_mul])
    have E : c j=0 := by
      by_cases T : c j=0
      · exact T
      · have N := c0 j
        have P := mul_pos (show 0< -(c i) by grind only) (show 0< -(c j) by grind only)
        grind only
    exact ⟨by apply Classical.byContradiction;intro h;have N:=L0 j;exact nz j (by grind only) E,E⟩

theorem relative_identity_score {U : Nat→R} {K : R} (cap : ∀ t,U t≤K) :
    RelativeScoreTail U U K := by
  refine ⟨cap,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,
    limit_const 0,limit_const 0,fun t=>?_⟩
  have E : U t-U t=0 := by grind only
  rw [E]
  unfold realAbs
  split <;> grind only

set_option maxHeartbeats 1500000 in
/-- A singleton supplies the sign on the common line. Every retained
group survives in the bounded case; otherwise only one group diverges
and all other projected group limits are zero. -/
theorem singleton_one_sided_macro_line_routes {d : Nat} {g : Type}
    (U P : Nat→g→Fin d→R) (Y : Nat→Fin d→R)
    (s : Nat→R) (w : Nat→g→R) (L c : g→R) (x : Fin d→R) (K : R)
    (xp : 0<dot x x) (s0 : ∀ t,0≤s t) (sL : RealConverges s 0)
    (yL : ∀ j,RealConverges (fun t=>s t*Y t j) (x j))
    (w0 : ∀ t i,0≤w t i) (L0 : ∀ i,0≤L i)
    (wL : ∀ i,RealConverges (fun t=>w t i) (L i))
    (pL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (c i*x j))
    (nz : ∀ i,L i=0→c i≠0)
    (pair : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K)
    (single : ∀ i,RelativeScoreTail (fun t=>dot (U t i) (Y t)) (fun t=>dot (P t i) (Y t)) K) :
    (∀ i j,i≠j→∃ h,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    ∃ i,L i=0 ∧ c i<0 ∧ ∀ j,j≠i→0<L j ∧ c j=0 ∧ ∀ a,RealConverges (fun t=>P t j a) 0 := by
  have S i : c i≤0 := by
    have F := normalized_relative_pair_score_nonpositive _ (fun t=>P t i) Y (fun t=>w t i) s
      K (L i) 0 _ x (single i) (fun t=>w0 t i) s0 (wL i) sL (by rw [AwgnFieldToolkit.mul_zero]) (pL i) yL
    rw [dot_scale_left_real] at F
    by_cases P : c i≤0
    · exact P
    · have T := mul_pos xp (show 0<c i by grind only)
      grind only
  have C (i j : g) (ne : i≠j) (z : L i*L j=0) : c i*c j≤0 := by
    have F := normalized_relative_pair_score_nonpositive _ (fun t=>P t i) (fun t=>P t j)
      (fun t=>w t i) (fun t=>w t j) K (L i) (L j) _ _ (pair i j ne)
      (fun t=>w0 t i) (fun t=>w0 t j) (wL i) (wL j) z (pL i) (pL j)
    rw [line_dot_product] at F
    by_cases P : c i*c j≤0
    · exact P
    · have T := mul_pos xp (show 0<c i*c j by grind only)
      grind only
  have recov (i : g) (p : 0<L i) (a : Fin d) : RealConverges (fun t=>P t i a) (c i/L i*x a) := by
    have H := recovery_limit_when_weight_positive _ _ _ _ p (wL i) (pL i a)
    have E : c i*x a/L i=c i/L i*x a := by grind only
    rwa [E] at H
  rcases one_sided_macro_line_coefficients L c L0 S nz C with ⟨all,non⟩|⟨i,iz,ic,rest⟩
  · left
    intro i j ne
    refine ⟨dot x x*(c i/L i)*(c j/L j),?_,?_⟩
    · have H := mul_nonneg (le_of_lt xp) (non i j)
      grind only
    · apply relative_score_tail_limit (pair i j ne)
      rw [←line_dot_product]
      exact limit_dot _ _ _ _ (recov i (all i)) (recov j (all j))
  · right
    refine ⟨i,iz,ic,fun j ne=>?_⟩
    have T := rest j ne
    refine ⟨T.1,T.2,fun a=>?_⟩
    have h := recov j T.1 a
    have E : c j/L j*x a=0 := by rw [T.2];grind only
    rwa [E] at h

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
