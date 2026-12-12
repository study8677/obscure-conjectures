import AWGNFourteenthBothGuardsFullTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.both_guards_second_opposed_only {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hb : B.b=2) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hp : ∀ a,B.k a=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ a b,RealConverges (fun t=>Z t (B.F a) b) (y a b)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (B.q+(B.b+f))) (c : Fin 3→R),
      Function.Injective I → (∀ a,g (I a)=0) → (∀ a,0<c a) →
      coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,∃ b,B.onePairTwoGuardIndices hb i b=I a) →
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesAllProbes i
    let Q := joinVectors E (joinVectors T U)
    (Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ L : LowAllGuardsInitialActivationSevenResidual B i j P y,
      ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,
      ∃ X : HistoricalCompactOn (L.stage.castSites (B.allSitesSuccLen i)) P.W0 ω v σ,
      (∀ u l,B.A k u≠B.activatesAllSites i l) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
      (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) ∧
      let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))
      let w : Fin 3→R := Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
      ∃ i j : Fin 3,i≠j ∧ w i=0 ∧ w j=0 ∧ ∃ c : R,0<c ∧ (∀ u,C i u+c*C j u=0) ∧
        (∀ q,q≠i→q≠j→dot (C i) (C q)=0 ∧ dot (C j) (C q)=0) ∧
        (∀ q : Fin f,dot (C i) (y q)=0 ∧ dot (C j) (y q)=0) := by
  intro V g I c inj wz cp dep bas inc T U E Q
  obtain ⟨L,kd,qi,qw,qy,qj,qk⟩ := B.all_guards_three_entry_dispatch hb i j k ij ik jk P K0 sp y yl
    I c inj wz cp dep bas inc
  have r : B.k i+B.b=3 := by rw [hp i,hb]
  rcases B.both_guards_secondary_plane i j k jk P sp y yl (by rw [hp i,hp j,hp k,hb]) L kd qi qw qy qj qk with
    direct|⟨σ,ss,X,circ⟩
  · exact Or.inl (Or.inl direct)
  rcases circ with pair|⟨z,⟨a,ap,bal,ind⟩,fy⟩
  · exact Or.inr ⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,pair⟩
  · exact Or.inl (Or.inr (B.both_guards_full_triangle i j k jk P K0 sp y yl r (hp j) (hp k) L kd σ ss X
      (z 0) (z 1) (z 2) a ap bal ind (fy 1) (fy 2) qi qw qy qj qk))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
