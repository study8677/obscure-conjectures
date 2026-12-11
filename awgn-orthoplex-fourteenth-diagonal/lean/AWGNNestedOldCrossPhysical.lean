import AWGNNestedFineCrossPhysical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 4100000 in
theorem nested_physical_old_cross_singleton_packets {a d : Nat}
    (A : Nat→Fin a→Fin d→R) (D : Nat→Fin d→R)
    (α Θ : Nat→Fin a→R) (s w lam z μ : Nat→R) (K L Rlim : R)
    (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (wp : ∀ t,0<w t) (lamp : ∀ t,0<lam t) (zp : ∀ t,0<z t) (μp : ∀ t,0<μ t) (RLp : 0<Rlim)
    (lo : ∀ t i,lam t*α t i≤2*Θ t i) (hi : ∀ t i,Θ t i≤2*(lam t*α t i))
    (cap : ∀ t i,dot (A t i) (D t)≤K)
    (Dlim : RealConverges (fun t=>w t*z t*(K-dot (coordinates (A t) (α t)) (D t))) L)
    (Rlim' : RealConverges (fun t=>(w t/lam t)*μ t/z t) Rlim)
    (roomA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) (roomD : RealConverges (fun t=>s t/z t) 0) :
    ∀ i,NestedDirectedSharpGauges s (fun t=>Θ t i) μ (fun t=>K-dot (A t i) (D t)) ∧
      NestedDirectedSharpGauges s μ (fun t=>Θ t i) (fun t=>K-dot (D t) (A t i)) := by
  let one : Fin 1→R := fun _=>1
  have om : finSum one=1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)+0=1
    grind only
  have oneC t : coordinates (fun _ : Fin 1=>D t) one=D t := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change 1*D t j+0=D t j
    grind only
  obtain ⟨C,Cp,Cbd⟩ := nested_macro_atom_normalized_cross_bound A (fun t (_ : Fin 1)=>D t) α
    (fun _=>one) w z K L (fun t i=>le_of_lt (αp t i)) (fun _ _=>by dsimp [one];grind only)
    α1 (fun _=>om) (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t)) (fun t i _=>cap t i)
    (by simpa only [oneC] using Dlim)
  let η := fun t=>lam t/w t
  have ηp t := (dual_positive_quantities_nonzero _ _ (lamp t) (wp t)).2.2.2
  have E t : μ t/(η t*z t)=(w t/lam t)*μ t/z t := by
    have J := div_mul_cancel (a:=lam t) (show w t≠0 by have p:=wp t;grind only)
    have R := div_mul_cancel (a:=w t) (show lam t≠0 by have p:=lamp t;grind only)
    have I := div_mul_cancel (a:=(w t/lam t)*μ t) (show z t≠0 by have p:=zp t;grind only)
    have P := mul_pos (ηp t) (zp t)
    have Y := div_mul_cancel (a:=μ t) (show η t*z t≠0 by grind only)
    have K := div_mul_cancel (a:=1) (show η t*z t≠0 by grind only)
    have G : (w t/lam t)*η t=1 := by
      have L := div_mul_cancel (a:=1) (show lam t≠0 by have p:=lamp t;grind only)
      dsimp [η] at *
      grind only
    have X := congrArg (fun x:R=>x*(1/(η t*z t))) (show
      (μ t/(η t*z t))*(η t*z t)=((w t/lam t)*μ t/z t)*(η t*z t) by grind only)
    grind only
  obtain ⟨ld,hd,ldp,hdp,Blo,Bhi⟩ := nested_gauge_calibration_from_ratio μ (fun t=>η t*z t)
    Rlim μp (fun t=>mul_pos (ηp t) (zp t)) RLp (by simpa only [E] using Rlim')
  intro i
  have Aeq t : η t*(w t*α t i)=lam t*α t i := by
    have J := div_mul_cancel (a:=lam t) (show w t≠0 by have p:=wp t;grind only)
    dsimp [η] at *
    grind only
  apply nested_sharp_gauges_both_orientations s (fun t=>Θ t i) μ (fun t=>w t*α t i) z η _ _ K
    (1/2) ld 2 hd C (fun t=>mul_pos (wp t) (αp t i)) zp ηp
    (by grind only) ldp (by grind only) (le_of_lt hdp) (le_of_lt Cp) ?_ ?_ ?_ ?_ ?_ (roomA i) roomD
  · intro t
    have R := mul_le_mul_of_nonneg_left (lo t i) (show (0:R)≤1/2 by grind only)
    have A := Aeq t
    grind only
  · intro t
    have R := hi t i
    have A := Aeq t
    grind only
  · intro t;have X:=Blo t;grind only
  · intro t;have X:=Bhi t;grind only
  · intro t
    have B := Cbd t i 0
    simpa only [one,Lean.Grind.Semiring.mul_one] using B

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
