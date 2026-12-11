import AWGNFourteenthRankThreeThreeCoversInitialAllThreeGuards
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights
import AWGNFourteenthHeightNineTwoCoversThreeGuardCircuitDispatch
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_three_covers_full_guard_tetrahedron {m n f h : Nat}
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
    ∀ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ d : Fin B.b,∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro V w I c Ii Iz cp cz bas hits
  classical
  let gi : Fin 3→Fin B.b := Fin.cast hb.symm
  let loc : Fin 3→Fin 4 := fun d=>Classical.choose (hits (gi d))
  have lm d : I (loc d)=Fin.natAdd B.q (Fin.castAdd f (gi d)) := Classical.choose_spec (hits (gi d))
  have li : Function.Injective loc := by
    intro a b eq
    have q := (lm a).symm.trans ((congrArg I eq).trans (lm b))
    have e := congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) q
    change B.q+a.val=B.q+b.val at e
    exact Fin.ext (by omega)
  have remain : ∀ a b c : Fin 4,a≠b→a≠c→b≠c→
      ∃ x,x≠a ∧ x≠b ∧ x≠c ∧ (∀ t,t=a∨t=b∨t=c∨t=x) := by decide
  obtain ⟨x,xa,xb,xc,all⟩ :=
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
  let Id : Fin 4→Fin (B.q+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) i)
    (fun d=>Fin.natAdd B.q (Fin.castAdd f (gi d)))
  have inc t : ∃ j,Id j=I t := by
    rcases all t with rfl|rfl|rfl|rfl
    · exact ⟨1,(lm 0).symm⟩
    · exact ⟨2,(lm 1).symm⟩
    · exact ⟨3,(lm 2).symm⟩
    · exact ⟨0,ix.symm⟩
  obtain ⟨cov,u,up,uz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨j,e⟩ := cov 0
    simpa only [e,Id,Fin.cases_zero,w,Fin.addCases_left] using Iz j
  let gc (d : Fin B.b) := u (Fin.cast hb d).succ
  let sG d := gc d/u 0
  have spG d : 0<sG d := (dual_positive_quantities_nonzero _ _ (up ((Fin.cast hb d).succ)) (up 0)).2.2.2
  have rel : (P.cov i).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) sG a)) := by
    funext a
    have z := congrFun uz a
    change finSum (fun t=>u t*V (Id t) a)=0 at z
    rw [AwgnFieldProjection.finSum_succ] at z
    change u 0*V (Id 0) a+finSum (fun d : Fin 3=>u d.succ*V (Id d.succ) a)=0 at z
    have row0 : V (Id 0)=(P.cov i).pk.val := by simp only [V,Id,Fin.cases_zero,Fin.addCases_left]
    have rowG (d : Fin 3) : V (Id d.succ)=v (B.D (gi d)) := by
      simp only [V,Id,Fin.cases_succ,Fin.addCases_right,Fin.addCases_left]
    have gEq : finSum (fun d : Fin 3=>u d.succ*V (Id d.succ) a)=coordinates (fun d=>v (B.D d)) gc a := by
      simp only [rowG,coordinates]
      have same : (fun d : Fin 3=>u d.succ*v (B.D (gi d)) a)=
          (fun d : Fin 3=>gc (Fin.cast hb.symm d)*v (B.D (Fin.cast hb.symm d)) a) := by
        funext d
        have e : Fin.cast hb (Fin.cast hb.symm d)=d := Fin.ext rfl
        simp only [gi,gc,e]
      rw [same]
      exact finSum_cast_real hb.symm (fun d=>gc d*v (B.D d) a)
    rw [row0,gEq] at z
    have nz : u 0≠0 := by have p:=up 0;grind only
    have scale : sG=(fun d=>(1/u 0)*gc d) := funext (fun d=>by dsimp [sG];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have id := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
    have l := congrArg (fun x:R=>x*(1/u 0)) z
    grind only
  exact B.rank_three_three_covers_initial_all_three_guards hq hb ha count i P K0 sp y yl iz sG spG rel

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
