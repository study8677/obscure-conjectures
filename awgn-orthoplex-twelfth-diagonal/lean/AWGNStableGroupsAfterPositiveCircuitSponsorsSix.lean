import AWGNNormalCircuitExcessGuardBudget
import AWGNPreparedGuardSponsorRay
import AWGNStableGroupsAfterLastGuard
import AWGNOpposedHistoricalSponsorsNoReturn
import AWGNThreeGroupTargetWitness
import AWGNPreparedFamilyLimitingTargets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem HistoricalCompactOn.polarOfDisjointCompactSponsor {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ)
    (sp : ∀ t,0<s t) (D : Fin d→R)
    (sponsor : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (fun j=> -D j))
    (dis : ∀ i j,sponsor.atoms i≠A j) :
    dot D P.val≤0 := by
  let τ := fun t=>L.σ (σ t)
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
  let V := fun t=>coordinates (fun j=>Z (τ t) (sponsor.atoms j)) (sponsor.coeff t)
  let p := fun t=>orthogonalResidual (fun j=>W (τ t) (P.block.p j)) (P.block.hp t) (U t)
  let q := fun t=>orthogonalResidual (fun j=>W (τ t) (sponsor.budget.p j)) (sponsor.budget.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>p t) 0
  have rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p t) (q t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A sponsor.atoms sponsor.goodAtoms dis
      (fun t=>L.θ (σ t)) sponsor.coeff sponsor.coeffNonneg sponsor.mass P.block sponsor.budget
  have lim : ∀ j,RealConverges (fun t=>sponsor.scale t*q t j) (sponsor.radius*D j) := by
    intro j
    have e : -(sponsor.radius*(-D j))=sponsor.radius*D j := by grind only
    rw [←e]
    exact sponsor.rayLimit j
  have pol := normalized_relative_pair_score_nonpositive _ p q w sponsor.scale K P.weight 0
    P.val (fun j=>sponsor.radius*D j) rel
    (fun _=>le_of_lt (compact_weight_positive _ _)) sponsor.scaleNonneg P.limW sponsor.vanishes
    (by rw [AwgnFieldToolkit.mul_zero]) P.limV lim
  rw [dot_scale_right_real] at pol
  have p0 : sponsor.radius * dot P.val D≤sponsor.radius*0 := by rwa [AwgnFieldToolkit.mul_zero]
  have out := positive_scale_le_cancel sponsor.radiusPos p0
  rwa [AwgnFieldProjection.dot_comm]

set_option maxHeartbeats 20000000 in
theorem stable_groups_after_positive_circuit_sponsors_six {m n a h f k q p : Nat} (b : Fin k→Nat) (r : Fin q→Nat)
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
    (V : Fin p→Fin (n+6)→R) (c : Fin p→R) (cp : ∀ i,0<c i)
    (czV : coordinates V c=(fun _=>0))
    (polarData : ∀ i,
      (∃ D : CentroidBlock m,good D ∧ ω D=0 ∧ (∀ j,D≠A j) ∧ v D=V i) ∨
      (∃ H : HistoricalGuardSponsor W Z o good s K S (fun j=> -V i j),∀ j k,H.atoms j≠A k))
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (C i j)) x=0)→(∀ i,dot (V i) x=0)→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv
  obtain ⟨σ,ss,⟨P⟩⟩ := act.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h τ ts
  have pol i : dot (V i) P.val≤0 := by
    rcases polarData i with ⟨D,g,z,s,e⟩|⟨H,hs⟩
    · rw [←e];exact P.polar D g s z
    · exact P.polarOfDisjointCompactSponsor sp (V i) (H.along τ ts) hs
  have orth i : dot (V i) P.val=0 := positive_dependency_polar_is_orthogonal V c cp czV P.val pol i
  have z := span P.val P.orthW P.orthE
    (fun i=>P.orthogonalPositiveCore (C i) (cg i) (cz i) (ca i) (γ i) (γp i) (γz i))
    orth
  have weight := P.mass
  have zero : coordSize (fun _ : Fin (n+6)=>(0:R))=0 := by
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
  rw [z,zero,AwgnFieldToolkit.add_zero] at weight
  have a0 j : RealConverges (fun t=>orthogonalResidual (fun i=>W (τ t) (P.block.p i)) (P.block.hp t)
    (coordinates (fun i=>Z (τ t) (A i)) (act.θ (σ t))) j) 0 := by
    have wp : 0<P.weight := by rw [weight];grind only
    have lim := recovery_limit_when_weight_positive _ _ _ _ wp P.limW (P.limV j)
    have eq : P.val j/P.weight=0 := by rw [congrFun z j,weight];grind only
    rwa [eq] at lim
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
