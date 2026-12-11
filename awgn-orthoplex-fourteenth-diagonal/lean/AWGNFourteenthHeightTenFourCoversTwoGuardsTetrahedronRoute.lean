import AWGNFourteenthFourTailRankExact
import AWGNFourteenthHeightTenTwoCoversTwoGuardCircuitDispatch
import AWGNFourteenthHeightNineTwoCoversTwoGuardsWithRetainedTerminal
import AWGNContainedFullCircuitReindex
import AWGNFourteenthTwoPairsTwoGuardsWithRetainedTerminal
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_ten_four_covers_two_guards_tetrahedron_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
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
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (∀ d : Fin B.b,∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  intro V w I c Ii Iz cp cz bas ort hits
  have wG (d : Fin B.b) : d=Fin.cast hb.symm 0 ∨ d=Fin.cast hb.symm 1 := by
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) (Fin.cast hb d) with left|right
    · exact Or.inl (Fin.ext (congrArg (fun a : Fin 2=>a.val) left))
    · exact Or.inr (Fin.ext (congrArg (fun a : Fin 2=>a.val) right))
  let d : Fin B.b := Fin.cast hb.symm 0
  let e : Fin B.b := Fin.cast hb.symm 1
  obtain ⟨a,ad⟩ := hits d
  obtain ⟨b,be⟩ := hits e
  have ab : a≠b := by
    intro p
    have eq := ad.symm.trans ((congrArg I p).trans be)
    have vals := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
    change B.q+0=B.q+1 at vals
    omega
  obtain ⟨u,z,ua,ub,za,zb,uz⟩ :=
    (by decide : ∀ a b : Fin 4,∃ u z,u≠a∧u≠b∧z≠a∧z≠b∧u≠z) a b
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
  have cover t (ta : t≠a) (tb : t≠b) : ∃ i : Fin B.q,I t=Fin.castAdd (B.b+f) i := by
    rcases split (I t) (Iz t) with ok|⟨q,qe⟩
    · exact ok
    · rcases wG q with eq|eq
      · have qd : q=d := eq
        rw [qd] at qe
        exact (ta (Ii (qe.trans ad.symm))).elim
      · have qe' : q=e := eq
        rw [qe'] at qe
        exact (tb (Ii (qe.trans be.symm))).elim
  obtain ⟨i,iu⟩ := cover u ua ub
  obtain ⟨j,jz⟩ := cover z za zb
  have ij : i≠j := fun p=>uz (Ii (iu.trans ((congrArg (Fin.castAdd (B.b+f)) p).trans jz.symm)))
  have missing {q : Nat} (hq : q=4) (i j : Fin q) :
      ∃ k l,i≠k∧j≠k∧i≠l∧j≠l∧k≠l := by
    subst q
    exact (by decide : ∀ i j : Fin 4,∃ k l,i≠k∧j≠k∧i≠l∧j≠l∧k≠l) i j
  obtain ⟨k,l,ik,jk,il,jl,kl⟩ := missing hq i j
  have rk := (B.four_tail_rank_exact hq count i j k l ij ik il jk jl kl).trans ha
  exact B.height_ten_two_covers_two_guard_circuit_dispatch hb i j k l ij ik jk il jl kl (by omega) P K0 sp y yl
    I c Ii Iz cp cz bas ort (by
      intro t
      rcases (by decide : ∀ a b u z : Fin 4,a≠b→u≠a→u≠b→z≠a→z≠b→u≠z→∀ t,t=a∨t=b∨t=u∨t=z)
        a b u z ab ua ub za zb uz t with rfl|rfl|rfl|rfl
      · exact ⟨2,ad.symm⟩
      · exact ⟨3,be.symm⟩
      · exact ⟨0,iu.symm⟩
      · exact ⟨1,jz.symm⟩)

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
