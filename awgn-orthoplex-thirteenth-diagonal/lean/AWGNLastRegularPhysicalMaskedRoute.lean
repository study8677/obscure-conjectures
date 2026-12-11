import AWGNOneReservedRegularOwner

import AWGNCoveringOwnerFullNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8400000 in
theorem physical_last_regular_masked_route {m n h a d k : Nat}
    (dim : d=n+h+1)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B) (fg : ∀ i,good (F i))
    (inj : Function.Injective (appendReservedOwner A B))
    (ab : ∀ i,A i≠B) (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠B)
    (s eps g : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (gp : ∀ t,0<g t) (η : Nat→Fin a→R) (θB : Nat→R)
    (η0 : ∀ t i,0≤η t i) (η1 : ∀ t,finSum (η t)=1)
    (v : Fin d→R) (VI : CoordinateIndependent (fun _ : Fin 1=>v))
    (vW : ∀ i,dot (W0 i) v=0) (vE : ∀ i,dot (E i) v=0)
    (f : Fin (k+1)→Fin d→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0) (fE : ∀ i j,dot (E i) (f j)=0)
    (C : R) (C0 : 0≤C) (covers : ∀ t i,(∀ j,o i≠A j)→o i≠B→centroidRawProfile (Z t (o i))≤C) :
    let hw := fr.2.2.2.2.2.2.2.1
    let all := appendReservedOwner A B
    let full := fun t=>appendReservedOwner (η t) (0:R)
    let ref := fun t=>appendReservedOwner (η t) (θB t)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (η t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t B) 0
    (∀ t i,dot (E i) (P t)=0) → (∀ j,RealConverges (fun t=>g t*P t j) 0) →
    RealConverges z 0 → (∀ j,RealConverges (fun t=>z t*Z t B j) (v j)) →
    (∀ t i,realAbs (projectionCoefficients (W t) (hw t) (coordinates (fun j=>Z t (all j)) (full t)) i)≤
      eps t*mixedOwnerRadius (fun i=>virtualOwnerTag all (o i)) s ref t i) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (U (σ t)) (fun i=>Z (σ t) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin d→R,∃ c : R,0<c ∧
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ y=(fun j=> -(c*v j)) ∧
        (∀ j,dot v (f j)=0) ∧ (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>g (σ t)/q t) 0 ∧
        RealConverges (fun t=>q t*z (σ t)*(K-dot (U (σ t)) (Z (σ t) B))) (-(dot y v))) := by
  intro hw all full ref U P z po pL zL vL coeff
  obtain ⟨_,ca,cf⟩ := regular_single_reserve_coefficients W hw Z o A B inj s eps η θB coeff
  let Head := joinVectors W0 E
  let HT := fun t=>joinVectors (W t) E
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join W0 E WI EI EW
  have HL i j : RealConverges (fun t=>HT t i j) (Head i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>HT t i j) (Head i j)) ?_ ?_ i
    · intro i;simpa only [Head,HT,joinVectors,Fin.addCases_left] using WL i j
    · intro i;simpa only [Head,HT,joinVectors,Fin.addCases_right] using limit_const (E i j)
  have Hp t i : dot (HT t i) (P t)=0 := by
    refine Fin.addCases (motive:=fun i=>dot (HT t i) (P t)=0) ?_ ?_ i
    · intro i;simpa only [HT,joinVectors,Fin.addCases_left] using orthogonal_residual_spec (W t) (hw t) (U t) i
    · intro i;simpa only [HT,joinVectors,Fin.addCases_right] using po t i
  have gen i (x : Fin d→R) (p : ∀ j,dot (W0 j) x=0) (q : ∀ j,dot (E j) x=0) :
      dot (Head i) x=0 := by
    refine Fin.addCases (motive:=fun i=>dot (Head i) x=0) ?_ ?_ i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_left] using p i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_right] using q i
  have vv (i j : Fin 1) (ne : i≠j) : dot v v≤0 := False.elim (ne (Subsingleton.elim i j))
  have proj := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>Z t B) z v vW vL
  obtain ⟨σ,ss,bd|⟨q,y,c,qp,qL,cp,yp,anti,recv,yL,gL,raw⟩⟩ := physical_last_regular_compact_route
    (h:=n+h) dim W W0 WL Head HI HT HL Z o good A (fun _=>B) F ag (fun _=>bg) fg
    (fun i _=>ab i) fa (fun i _=>fb i) s eps g K H Q S G fr sp sL ep eL gp η η0 η1
    (fun _=>v) VI (fun i _=>gen i v vW vE) vv f fl (fun i j=>gen i (f j) (fun l=>fW l j) (fun l=>fE l j)) C C0
    (fun t i ha hb=>covers t i ha (hb 0)) Hp pL (fun _=>zL) (fun _=>vL) (fun _=>proj) ca cf
  · exact ⟨σ,ss,Or.inl bd⟩
  · refine ⟨σ,ss,Or.inr ⟨q,y,c 0,cp 0,qp,qL,?_,recv 0 (cp 0),yL,gL,raw 0⟩⟩
    rw [anti]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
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
