import AWGNRegularRecycledProbeRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 10000000 in
theorem regular_next_stage_historical_after_singleton {a d : Nat} (_anchor : Fin a)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin d→R)
    (s w q g N z : Nat→R) (α α' : Nat→Fin a→R) (β : Nat→R) (c : R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (gp : ∀ t,0<g t) (qp : ∀ t,0<q t)
    (Np : ∀ t,0<N t) (gEq : ∀ t,g t=w t*N t)
    (zp : ∀ t,0<z t) (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (bp : ∀ t,0<β t)
    (am : ∀ t,finSum (α t)=1)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (sw : RealConverges (fun t=>s t/w t) 0) (sn : RealConverges (fun t=>s t*N t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (zl : RealConverges z 0) (zr : RealConverges (fun t=>s t/z t) 0)
    (cp : 0<c) (cal : RealConverges (fun t=>q t*β t/z t) c)
    (zB : ∀ t,z t*centroidRawProfile (B t)=1)
    (oldR : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (oldF : ∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,centroidRawProfile (A t i)≤M t*(N t*α t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*centroidRawProfile (A t i)=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*α t i/z' t) C)) :
    let raw := fun t=>appendReservedOwner (α' t) (β t)
    let total := fun t=>finSum (raw t)
    let η := fun t i=>raw t i/total t
    let W := fun t=>appendReservedOwner (A t) (B t)
    let newN := fun t=>N t*total t
    let newW := fun t=>q t/N t
    let next := fun t=>q t*total t
    (∀ t,0<newN t) ∧ (∀ t,0<newW t) ∧ (∀ t,0<next t) ∧ (∀ t,next t=newW t*newN t) ∧
    RealConverges (fun t=>s t*newN t) 0 ∧ RealConverges (fun t=>s t/newW t) 0 ∧
    (∀ i,RealConverges (fun t=>s t/(next t*η t i)) 0) ∧
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧
      (∀ t,centroidRawProfile (W t i)≤M t*(newN t*η t i)) ∧ RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*centroidRawProfile (W t i)=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ (∀ t,z' t≤C*next t*η t i))) := by
  intro raw total η W newN newW next
  have totalP t : 0<total t := by
    have A := AwgnFieldProjection.finSum_nonneg (α' t) (fun i=>le_of_lt (ap' t i))
    dsimp only [total,raw]
    rw [appended_reserved_owner_mass]
    have B:=bp t
    grind only
  have totalHi t : total t≤2*(1+β t) := by
    have H := AwgnFieldProjection.finSum_le (α' t) (fun i=>(2:R)*α t i) (hi t)
    rw [AwgnFieldProjection.finSum_scale,am] at H
    dsimp only [total,raw]
    rw [appended_reserved_owner_mass]
    have Q := bp t
    grind only
  have mass := regular_nested_mass_room s w q g N total (fun t (_ : Fin 1)=>β t)
    (fun t (_ : Fin 1)=>z t) (fun _=>c) sp wp qp Np (fun t=>le_of_lt (totalP t))
    (fun t _=>zp t) gEq (fun t=>by simpa only [regular_one_mass_sum] using totalHi t)
    sn sw gap (fun _=>zl) (fun _=>cal)
  obtain ⟨pw,identity,swn,snn⟩ := regular_reblend_preserves_historical_slow_reference s w q g N total wp qp Np gEq sw gap mass
  have eq t i : next t*η t i=q t*raw t i := by
    have M := div_mul_cancel (a:=raw t i) (show total t≠0 by have H:=totalP t;grind only)
    dsimp [next,η]
    grind only
  have factor t i : newN t*η t i=N t*raw t i := by
    have M := div_mul_cancel (a:=raw t i) (show total t≠0 by have H:=totalP t;grind only)
    dsimp [newN,η]
    grind only
  have roomA i : RealConverges (fun t=>s t/(q t*α' t i)) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>q t*α t i) (fun t=>q t*α' t i) 2
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (qp t) (ap t i)) (fun t=>mul_pos (qp t) (ap' t i))
      (by grind only) ?_ (nested_fine_room_product s g q (fun t=>α t i) gp qp (fun t=>ap t i) (oldR i) gap)
    intro t
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lo t i) (le_of_lt (qp t))
    grind only
  obtain ⟨L,Lp,Lb⟩ := regular_calibration_positive_lower_bound q β z c qp bp zp cp cal
  have roomB : RealConverges (fun t=>s t/(q t*β t)) 0 :=
    nested_room_from_pointwise_comparison s z (fun t=>q t*β t) L (fun t=>le_of_lt (sp t)) zp
      (fun t=>mul_pos (qp t) (bp t)) (le_of_lt Lp) (fun t=>by have Q:=Lb t;grind only) zr
  refine ⟨fun t=>mul_pos (Np t) (totalP t),pw,fun t=>mul_pos (qp t) (totalP t),(fun t=>(identity t).symm),snn,swn,?_,?_⟩
  · intro i
    simp only [eq]
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s t/(q t*raw t i)) 0) ?_ ?_ i
    · intro j;simpa only [raw,append_reserved_owner_left] using roomA j
    · intro j;simpa only [raw,append_reserved_owner_right] using roomB
  · let Out := fun i=>(∃ M : Nat→R,(∀ t,0≤M t) ∧
      (∀ t,centroidRawProfile (W t i)≤M t*(newN t*η t i)) ∧ RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*centroidRawProfile (W t i)=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ (∀ t,z' t≤C*next t*η t i))
    change ∀ i,Out i
    refine Fin.addCases (motive:=Out) ?_ ?_
    · intro i
      rcases oldF i with ⟨M,M0,maj,sm⟩|⟨z',C,Cp,zp',zP,rZ,rC⟩
      · left
        refine ⟨fun t=>2*M t,fun t=>AwgnFieldToolkit.mul_nonneg (by grind only) (M0 t),?_,?_⟩
        · intro t
          simp only [W,raw,factor,append_reserved_owner_left]
          have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lo t i)
            (AwgnFieldToolkit.mul_nonneg (M0 t) (le_of_lt (Np t)))
          exact AwgnFieldToolkit.le_trans (maj t) (by grind only)
        · have E t : s t*s t*(2*M t)=2*(s t*s t*M t) := by grind only
          simpa only [E] using dual_scale_const_limit _ 2 sm
      · right
        obtain ⟨L,Lp,lb⟩ := regular_calibration_positive_lower_bound g (fun t=>α t i) z' C gp (fun t=>ap t i) zp' Cp rC
        obtain ⟨J,Jp,jb⟩ := regular_prior_lower_after_retune z' g q (fun t=>α t i) (fun t=>α' t i)
          L zp' gp qp (fun t=>ap t i) (fun t=>ap' t i) Lp lb (fun t=>lo t i) gap
        exact ⟨z',J,Jp,zp',fun t=>by simpa only [W,append_reserved_owner_left] using zP t,
          rZ,fun t=>by
            have ee : J*next t*η t (Fin.castAdd 1 i)=J*(next t*η t (Fin.castAdd 1 i)) := by grind only
            rw [ee,eq]
            simp only [raw,append_reserved_owner_left]
            have H := jb t
            grind only⟩
    · intro i
      exact Or.inr ⟨z,L,Lp,zp,fun t=>by simpa only [W,append_reserved_owner_right] using zB t,
        zr,fun t=>by
          have ee : L*next t*η t (Fin.natAdd a i)=L*(next t*η t (Fin.natAdd a i)) := by grind only
          rw [ee,eq]
          simp only [raw,append_reserved_owner_right]
          have H := Lb t
          grind only⟩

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
