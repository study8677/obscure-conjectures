import AWGNMinimalNonacutePositiveCircuit
import AWGNNestedFiveEntryCensus
import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos mul_le_mul_of_nonneg_left le_of_lt div_mul_cancel)
open AwgnBisection (dyadicWidth)

set_option maxHeartbeats 1600000 in
theorem vanishing_rate_slow_square_envelope (A : Nat→R) (AL : RealConverges A 0) :
    ∃ L : Nat→R, (∀ t,0<L t) ∧ RealConverges (fun t=>1/L t) 0 ∧
      ∃ C : R,0≤C ∧ ∀ t,(L t*L t)*A t≤C := by
  classical
  let w := fun n=>ofRat (dyadicWidth 1 n)
  have wp n : 0<w n := (rat_lt_iff 0 _).mpr (dyadic_positive n)
  let g := fun n=>(1:R)/w n
  have gp n : 0<g n := inverse_positive_of_positive _ (wp n)
  let p := fun t n=>t≤n ∨ 1<(g n*g n)*A t
  have first t := least_natural_witness (p t) t (Or.inl (Nat.le_refl t))
  let n := fun t=>Classical.choose (first t)
  have spec t := Classical.choose_spec (first t)
  have allSmall (m : Nat) : ∃ N,∀ t,N≤t→∀ j,j≤m→(g j*g j)*A t≤1 := by
    induction m with
    | zero =>
      have q := mul_pos (gp 0) (gp 0)
      obtain ⟨N,H⟩ := AL (1/(g 0*g 0)) (inverse_positive_of_positive _ q)
      refine ⟨N,fun t hn j hj=>?_⟩
      have j0 : j=0 := by omega
      subst j
      have AA : A t≤1/(g 0*g 0) := by have hh:=(H t hn).1;grind only
      have E := mul_le_mul_of_nonneg_left AA (le_of_lt q)
      have X := div_mul_cancel (a:=(1:R)) (show g 0*g 0≠0 by grind only)
      grind only
    | succ m ih =>
      obtain ⟨N,base⟩ := ih
      have q := mul_pos (gp (m+1)) (gp (m+1))
      obtain ⟨M,H⟩ := AL (1/(g (m+1)*g (m+1))) (inverse_positive_of_positive _ q)
      refine ⟨max M N,fun t ht j hj=>?_⟩
      by_cases e : j=m+1
      · subst j
        have AA : A t≤1/(g (m+1)*g (m+1)) := by
          have hh := (H t (Nat.le_trans (Nat.le_max_left _ _) ht)).1
          grind only
        have E := mul_le_mul_of_nonneg_left AA (le_of_lt q)
        have X := div_mul_cancel (a:=(1:R)) (show g (m+1)*g (m+1)≠0 by grind only)
        grind only
      · exact base t (Nat.le_trans (Nat.le_max_right _ _) ht) j (by omega)
  let L := fun t=>g (n t-1)
  refine ⟨L,fun _=>gp _,?_,?_⟩
  · intro e ep
    obtain ⟨r,rp,re⟩ := embedded_positive_lower_bound e ep
    obtain ⟨m,Hm⟩ := dyadic_tail r rp
    obtain ⟨N,HN⟩ := allSmall m
    refine ⟨max N (m+1),fun t ht=>?_⟩
    have nm : m<n t := by
      apply Classical.byContradiction
      intro h
      have nt : n t≤m := by omega
      have used := (spec t).2.1
      rcases used with nt'|bad
      · have ht' := Nat.le_trans (Nat.le_max_right N (m+1)) ht
        change t≤n t at nt'
        omega
      · have le := HN t (Nat.le_trans (Nat.le_max_left _ _) ht) (n t) nt
        grind only
    have sm : w (n t-1)<ofRat r := (rat_lt_iff _ _).mpr (Hm _ (by omega))
    have eq : 1/L t=w (n t-1) := by
      let v := w (n t-1)
      change 1/(1/v)=v
      simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Semiring.one_mul,Lean.Grind.Field.inv_inv]
    change 1/L t - 0 < e ∧ 0 - 1/L t < e
    rw [eq]
    have Q := wp (n t-1)
    exact ⟨by grind only,by grind only⟩
  · obtain ⟨C,Cp,HC⟩ := dual_global_positive_bound_of_convergence A 0 AL
    refine ⟨C+1,by grind only,fun t=>?_⟩
    by_cases e : n t=0
    · have eq : L t=1 := by
        change g (n t-1)=1
        rw [e]
        change (1:R)/1=1
        rw [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_one,Lean.Grind.Semiring.one_mul]
      rw [eq]
      have cap := HC t
      have base := (realAbs_bounds (A t)).2.2
      grind only
    · have min := (spec t).2.2
      change ∀ j,j<n t→¬p t j at min
      have small := min (n t-1) (by omega)
      have cap : (g (n t-1)*g (n t-1))*A t≤1 := by
        apply Classical.byContradiction
        intro h
        apply small
        exact Or.inr (by grind only)
      change (g (n t-1)*g (n t-1))*A t≤C+1
      grind only

set_option maxHeartbeats 1600000 in
theorem directed_sharp_gauges_of_exact_rate (s u v D : Nat→R)
    (sp : ∀ t,0<s t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (rate : RealConverges (fun t=>s t*s t*D t*v t/u t) 0) :
    NestedDirectedSharpGauges s u v D := by
  obtain ⟨L,Lp,L0,C,C0,bd⟩ := vanishing_rate_slow_square_envelope _ rate
  let g := fun t=>s t*L t
  let h := fun t=>(v t/u t)*g t
  let e := fun t=>u t/g t
  have gp t : 0<g t := mul_pos (sp t) (Lp t)
  have hp t : 0<h t := mul_pos (dual_positive_quantities_nonzero _ _ (vp t) (up t)).2.2.2 (gp t)
  have ep t : 0<e t := (dual_positive_quantities_nonzero _ _ (up t) (gp t)).2.2.2
  have eg t : e t*g t=u t := div_mul_cancel (by have p:=gp t;grind only)
  have eh t : e t*h t=v t := by
    have r := div_mul_cancel (a:=v t) (show u t≠0 by have p:=up t;grind only)
    have H := eg t
    dsimp only [h]
    grind only
  have eq t : (g t*h t)*D t=(L t*L t)*(s t*s t*D t*v t/u t) := by
    dsimp only [h,g]
    simp only [Lean.Grind.Field.div_eq_mul_inv]
    grind only
  have eqL : (fun t=>s t/g t)=(fun t=>1/L t) := by
    funext t
    have hn : s t≠0 := by have pos := sp t;grind only
    change s t/(s t*L t)=1/L t
    simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul,←Lean.Grind.Semiring.mul_assoc,
      Lean.Grind.Field.mul_inv_cancel hn,Lean.Grind.Semiring.one_mul]
  refine ⟨⟨g,h,e,1,1,C,gp,hp,ep,by grind only,by grind only,C0,?_,?_,?_,eqL.symm ▸ L0⟩⟩
  · intro t;rw [Lean.Grind.Semiring.one_mul,eg]; exact AwgnFieldToolkit.le_refl
  · intro t;rw [Lean.Grind.Semiring.one_mul,eh]; exact AwgnFieldToolkit.le_refl
  · intro t;rw [eq];exact bd t

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
