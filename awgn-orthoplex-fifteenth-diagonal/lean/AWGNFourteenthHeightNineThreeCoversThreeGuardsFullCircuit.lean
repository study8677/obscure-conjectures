import AWGNFourteenthHeightNineTwoCoversThreeGuardCircuitDispatch
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_three_covers_three_guards_full_circuit {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let w : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 5→Fin (B.q+(B.b+f))) (c : Fin 5→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (∀ d : Fin B.b,∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)) →
      Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  intro V w I c Ii Iz cp cz bas ort hits
  classical
  let gi : Fin 3→Fin B.b := Fin.cast hb.symm
  let loc : Fin 3→Fin 5 := fun d=>Classical.choose (hits (gi d))
  have lm d : I (loc d)=Fin.natAdd B.q (Fin.castAdd f (gi d)) := Classical.choose_spec (hits (gi d))
  have li : Function.Injective loc := by
    intro a b eq
    have q := (lm a).symm.trans ((congrArg I eq).trans (lm b))
    have e := congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) q
    change B.q+a.val=B.q+b.val at e
    exact Fin.ext (by omega)
  have remain : ∀ a b c : Fin 5,a≠b→a≠c→b≠c→
      ∃ x y,x≠y ∧ x≠a ∧ x≠b ∧ x≠c ∧ y≠a ∧ y≠b ∧ y≠c ∧ (∀ t,t=a∨t=b∨t=c∨t=x∨t=y) := by decide
  obtain ⟨x,y',xy,xa,xb,xc,ya,yb,yc,all⟩ :=
    remain (loc 0) (loc 1) (loc 2) (fun e=>(by decide : (0 : Fin 3)≠1) (li e))
      (fun e=>(by decide : (0 : Fin 3)≠2) (li e)) (fun e=>(by decide : (1 : Fin 3)≠2) (li e))
  have split x : w x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    refine Fin.addCases (motive:=fun x=>w x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>w (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [w,Fin.addCases_right] using eq
        grind only
  have cover t (ta : t≠loc 0) (tb : t≠loc 1) (tc : t≠loc 2) : ∃ i : Fin B.q,I t=Fin.castAdd (B.b+f) i := by
    rcases split (I t) (Iz t) with ok|⟨q,qe⟩
    · exact ok
    · let a := Fin.cast hb q
      have g : q=gi a := Fin.ext rfl
      have e : t=loc a := Ii (qe.trans ((congrArg (fun q=>Fin.natAdd B.q (Fin.castAdd f q)) g).trans (lm a).symm))
      rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with z|z|z
      · exact (ta (e.trans (congrArg loc z))).elim
      · exact (tb (e.trans (congrArg loc z))).elim
      · exact (tc (e.trans (congrArg loc z))).elim
  obtain ⟨i,ix⟩ := cover x xa xb xc
  obtain ⟨j,jy⟩ := cover y' ya yb yc
  have ij : i≠j := fun e=>xy (Ii (ix.trans ((congrArg (Fin.castAdd (B.b+f)) e).trans jy.symm)))
  have missing {q : Nat} (hq : q=3) (i j : Fin q) : ∃ k,i≠k ∧ j≠k := by
    subst q
    exact (by decide : ∀ i j : Fin 3,∃ k,i≠k ∧ j≠k) i j
  obtain ⟨k,ik,jk⟩ := missing hq i j
  have rk := (B.three_tail_rank_exact count hq i j k ij ik jk).trans ha
  exact B.height_nine_two_covers_three_guard_circuit_dispatch hb i j k ij ik jk rk P K0 sp y yl
    I c Ii Iz cp cz bas ort (by
      intro t
      rcases all t with rfl|rfl|rfl|rfl|rfl
      · exact ⟨2,(lm 0).symm⟩
      · exact ⟨3,(lm 1).symm⟩
      · exact ⟨4,(lm 2).symm⟩
      · exact ⟨0,ix.symm⟩
      · exact ⟨1,jy.symm⟩)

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
