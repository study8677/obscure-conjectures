import AWGNFourteenthOpposedTwoGuardFullCircuit
import AWGNAppendGuardSizedWitness
import AWGNFourteenthOpposedNormalPlaneFrame
import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_at_most_three {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let ρ := fun t=>R0.σ t+H.J
    let p := (P.cov k).pk
    let F : Fin (B.b+f)→CentroidBlock m := Fin.addCases B.D B.F
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let C := fun t=>coordinates (fun a=>Z (ρ t) (B.A k a)) (p.α (ρ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (C t)
    let Raw : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>C t)) (fun a=>Z (ρ t) (F a))
    let Pr : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (Q t) (fun _ : Fin 1=>T t)) (fun a=>Z (ρ t) (F a))
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun d=>v (B.D d)) y)
    (Nonempty (DependentSizedSubtargetWitness (2+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
      OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Pr t a) (Pr t b)) K) ∧
     ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(B.b+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (∃ t,(I t).val<2)) := by
  classical
  intro ρ p F U C Q T Raw Pr g V
  rcases R0.opposed_two_guard_three_space ki kj rank hb qd sp yl with direct|⟨rel,a,I,c,al,ah,Ii,Iz,cp,cz,ci,out,_⟩
  · exact Or.inl (Or.inl direct)
  by_cases full : a=3
  · subst a
    exact Or.inl (Or.inr (R0.opposed_two_guard_full_circuit ki kj rank hb qd K0 sp yl I c Ii Iz cp cz ci out))
  have someMacro : ∃ t,(I t).val<2 := by
    apply Classical.byContradiction
    intro none
    have isGuard (t : Fin (a+1)) : ∃ d : Fin B.b,I t=Fin.natAdd 2 (Fin.castAdd f d) := by
      have no (j : Fin (2+(B.b+f))) : j=I t→∃ d : Fin B.b,I t=Fin.natAdd 2 (Fin.castAdd f d) := by
        refine Fin.addCases (motive:=fun j=>j=I t→∃ d : Fin B.b,I t=Fin.natAdd 2 (Fin.castAdd f d)) ?_ ?_ j
        · intro j e
          apply (none ⟨t,?_⟩).elim
          rw [←e]
          exact j.isLt
        · intro j
          refine Fin.addCases (motive:=fun j=>Fin.natAdd 2 j=I t→∃ d : Fin B.b,I t=Fin.natAdd 2 (Fin.castAdd f d)) ?_ ?_ j
          · exact fun d e=>⟨d,e.symm⟩
          · intro d e
            have q := Iz t
            rw [←e] at q
            simp only [Fin.addCases_right] at q
            grind only
      exact no _ rfl
    let J t := Classical.choose (isGuard t)
    have he t : I t=Fin.natAdd 2 (Fin.castAdd f (J t)) := Classical.choose_spec (isGuard t)
    have Ji : Function.Injective J := fun l r e=>Ii ((he l).trans ((congrArg (fun x=>Fin.natAdd 2 (Fin.castAdd f x)) e).trans (he r).symm))
    have dep : CoordinateIndependent (fun t=>v (B.D (J t))) :=
      independent_injective_owner_subframe (fun t=>v (B.D t)) B.dd J (fun _ _ e=>Ji e)
    have d : coordinates (fun t=>v (B.D (J t))) c=(fun _=>0) := by
      simpa only [he,V,Fin.addCases_right,Fin.addCases_left] using cz
    have bad := dep c (fun j=>congrFun d j) 0
    have pos := cp 0
    grind only
  exact Or.inr ⟨rel,a,I,c,al,by omega,Ii,Iz,cp,cz,ci,out,someMacro⟩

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
