import AWGNHistoryClosedByAllSpentAxes
import AWGNThreeGroupTargetWitness
import AWGNPreparedFamilyLimitingTargets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure StableGroupTargetWitness {m d f : Nat} (k : Nat) (good : CentroidBlock m→Prop)
    (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m) where
  σ : Nat→Nat
  ss : StrictSteps σ
  arity : Fin k→Nat
  A : (i : Fin k)→Fin (arity i+1)→CentroidBlock m
  ag : ∀ i j,good (A i j)
  aa : ∀ i j,i≠j→∀ u w,A i u≠A j w
  af : ∀ i j k,A i j≠F k
  α : Nat→(i : Fin k)→Fin (arity i+1)→R
  ap : ∀ t i j,0≤α t i j
  am : ∀ t i,finSum (α t i)=1
  edges : HasTargetDotEdges (k+f) (fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z (σ t) (A i j)) (α t i)) (fun i=>Z (σ t) (F i)))

set_option maxHeartbeats 20000000 in
theorem stable_groups_after_last_guard_six {m n a h f g k q : Nat} (b : Fin k→Nat) (r : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (E : Fin h→Fin (n+6)→R) (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j k,B i j≠A k) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (β : Nat→(i : Fin k)→Fin (b i+1)→R) (βp : ∀ t i j,0≤β t i j) (βm : ∀ t i,finSum (β t i)=1)
    (PB : ∀ i,PreparedBlockCrossBudget W Z o good s K S (B i) (fun t=>β t i))
    (b0 : ∀ i j,RealConverges (fun t=>orthogonalResidual (fun k=>W t ((PB i).p k)) ((PB i).hp t)
      (coordinates (fun k=>Z t (B i k)) (β t i)) j) 0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k)
    (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (C : (i : Fin q)→Fin (r i)→CentroidBlock m) (cg : ∀ i j,good (C i j))
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (cz : ∀ i j,ω (C i j)=0) (ca : ∀ i j k,C i j≠A k)
    (γ : (i : Fin q)→Fin (r i)→R) (γp : ∀ i j,0<γ i j)
    (γz : ∀ i,coordinates (fun j=>v (C i j)) (γ i)=(fun _=>0))
    (D : Fin g→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0) (da : ∀ i j,D i≠A j)
    (hist : ∀ i,HistoricalGuardSponsor W Z o good s K S (v (D i)))
    (sdis : ∀ i j k,(hist i).atoms j≠A k)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (C i j)) x=0)→(∀ i,dot (v (D i)) x=0)→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv
  obtain ⟨σ,ss,⟨P⟩⟩ := act.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h τ ts
  obtain ⟨av,aw,a0⟩ := P.zeroOfConsumedSpan sp r C cg cz ca γ γp γz D dg dz da
    (fun i=>(hist i).along τ ts) sdis span
  let ar : Fin (k+1)→Nat := Fin.cases a b
  let atoms : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A B
  let alpha : Nat→(i : Fin (k+1))→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (act.θ (σ t)) (β (τ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (atoms i) (fun t=>alpha t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>alpha t i))
      P.block (fun j=>(PB j).alongPreparedFamily τ ts)
  have gg i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) ag bg i
  have sep i j (ne : i≠j) : ∀ u w,atoms i u≠atoms j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w)
        (fun h=>(h rfl).elim) (fun j _ u w=>Ne.symm (ba j w u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w)
        (fun _=>ba i) (fun j h=>bb i j (fun e=>h (congrArg Fin.succ e))) j
  have fsep i j : ∀ k,F i≠atoms j k := Fin.cases (motive:=fun j=>∀ k,F i≠atoms j k) (fa i) (fb i) j
  have ap t i : ∀ j,0≤alpha t i j := Fin.cases (motive:=fun i=>∀ j,0≤alpha t i j)
    (fun j=>le_of_lt (act.tp _ _)) (βp (τ t)) i
  have am t i : finSum (alpha t i)=1 := Fin.cases (motive:=fun i=>finSum (alpha t i)=1) (act.tm _) (βm (τ t)) i
  have zeros i j : RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((prep i).p k)) ((prep i).hp t)
      (coordinates (fun k=>Z (τ t) (atoms i k)) (alpha t i)) j) 0 :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((prep i).p k)) ((prep i).hp t)
      (coordinates (fun k=>Z (τ t) (atoms i k)) (alpha t i)) j) 0)
      (a0 j) (fun i=>Lτ _ _ (b0 i j)) i
  have ed := prepared_block_family_limiting_nonnegative_target_edges (fun i=>ar i+1)
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) atoms gg sep alpha ap am prep F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (τ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    (fun _ _=>0) (fun _ _=>0) (fun i j=>Lτ _ _ (f0 i j)) zeros
    (fun i j _=>by
      have u (idx : Fin (k+1+f)) : Fin.addCases (fun (_ : Fin (k+1)) (_ : Fin (n+6))=>(0:R))
          (fun (_ : Fin f) _=>0) idx=(fun _=>0) := Fin.addCases (motive:=fun idx=>Fin.addCases
            (fun (_ : Fin (k+1)) (_ : Fin (n+6))=>(0:R)) (fun (_ : Fin f) _=>0) idx=(fun _=>0))
              (fun _=>by rw [Fin.addCases_left]) (fun _=>by rw [Fin.addCases_right]) idx
      dsimp only
      rw [u i,u j,AwgnFieldProjection.dot_zero_right]
      grind only)
  exact ⟨⟨τ,ts,ar,atoms,gg,sep,(fun i j k=>Ne.symm (fsep k i j)),alpha,ap,am,ed⟩⟩

theorem StableGroupTargetWitness.energy {m d f k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    {F : Fin f→CentroidBlock m} (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (P : StableGroupTargetWitness k (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) F)
    (kf : 0<k+f)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+f:Nat):R))*(((k+f:Nat):R))-((k+f:Nat):R))-ε≤orderedTangentEnergy φ (T (P.σ t)*T (P.σ t)) (X (P.σ t)) := by
  have E := dependent_family_target_dot_edges_energy P.arity kf C full reg ho
    (fun t=>X (P.σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) P.σ P.ss) (fun t=>T (P.σ t))
    P.A F P.ag fm P.af P.aa fi P.α P.ap P.am φ φ0 φ1 P.edges
  exact E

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
