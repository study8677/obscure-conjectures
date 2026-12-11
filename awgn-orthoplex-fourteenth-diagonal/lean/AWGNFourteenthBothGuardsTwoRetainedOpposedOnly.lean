import AWGNFourteenthBothGuardsHistoryOpposed
import AWGNThreePlaneOpposedPairOrientation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.both_guards_two_retained_opposed_only {m n f h : Nat}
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
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ L : LowAllGuardsInitialActivationSevenResidual B i j P y,
      ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,
      ∃ X : HistoricalCompactOn (L.stage.castSites (B.allSitesSuccLen i)) P.W0 ω v σ,
      (∀ u l,B.A k u≠B.activatesAllSites i l) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
      (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) ∧
      let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))
      let w : Fin 3→R := Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
      CompactPlaneOpposedExterior C w y 1 2 := by
  intro V g I c inj wz cp dep bas inc T U E Q
  rcases B.both_guards_second_opposed_only hb i j k ij ik jk hp P K0 sp y yl I c inj wz cp dep bas inc with
    (direct|done)|⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,pair⟩
  · exact Or.inl (Or.inl direct)
  · exact Or.inl (Or.inr (Or.inr done))
  have Ej a : dot (E a) (P.cov j).pk.val=0 := by
    simpa only [Q,joinVectors,Fin.addCases_left] using qj (Fin.castAdd (B.k j+B.k k) a)
  have Ek a : dot (E a) (P.cov k).pk.val=0 := by
    simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a)
  have orth l (il : i≠l) a u : dot (E a) (v (B.A l u))=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v (B.A l u))=0)
      (fun a=>by simpa only [E,activatesAllProbes,joinVectors,Fin.addCases_left] using B.ao i l il a.succ u)
      (fun a=>by
        simp only [E,activatesAllProbes,joinVectors,Fin.addCases_right,dot_comm (v (B.D a))]
        exact B.ed l u a) a
  let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))
  let w : Fin 3→R := Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
  rcases three_plane_opposed_exterior_orient (C:=C) (g:=w) (y:=y) pair with
    ⟨xz,jz,r,rp,opp,co,fy⟩|⟨xz,kz,r,rp,opp,co,fy⟩|op
  · exact Or.inl (Or.inr (B.both_guards_history_opposed i j k jk P K0 sp y yl
      (by rw [hp i,hp j,hp k,hb]) j L L.jdis kd (orth j ij) (orth k ik) σ ss X xz jz r rp opp
      (co 2 (by decide) (by decide)).2 (fun a=>(fy a).2) Ej Ek))
  · exact Or.inl (Or.inr (B.both_guards_history_opposed i k j (Ne.symm jk) P K0 sp y yl
      (by rw [hp i,hp j,hp k,hb]) j L kd L.jdis (orth k ik) (orth j ij) σ ss X xz kz r rp opp
      (co 1 (by decide) (by decide)).2 (fun a=>(fy a).2) Ek Ej))
  · exact Or.inr ⟨L,σ,ss,X,kd,qi,qw,qy,qj,qk,op⟩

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
