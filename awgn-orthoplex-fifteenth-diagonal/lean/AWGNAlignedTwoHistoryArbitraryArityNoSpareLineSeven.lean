import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (apos : 0<a) (bpos : 0<b)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=6)
    (DI : CoordinateIndependent (joinVectors E D))
    (DW : ∀ i j,dot (W0 i) (joinVectors E D j)=0)
    (DA : ∀ i,dot (joinVectors E D i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E D i) PB.val=0)
    (DY : ∀ i j,dot (joinVectors E D i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  classical
  let good := fun D=>D∈base
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let α := fun t=>L.θ (σ t)
  let β := fun t=>R'.θ (σ t)
  let X := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
  let xR := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (X t)
  let vR := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>xR t) 0
  let vr := fun t=>compactSiteWeight (fun _ : Fin 1=>vR t) 0
  let J := joinVectors E D
  let N := joinVectors W0 J
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 DI DW
  have orth (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zd : ∀ i,dot (J i) z=0) i :
      dot (N i) z=0 := Fin.addCases (motive:=fun j=>dot (N j) z=0)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_left] using zw j)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_right] using zd j) i
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have d2 : (n+(e+h))+1=n+7 := by omega
  rcases two_prepared_compact_dim_targets d2 N NI
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) A B F bg fg ba fa fb
    α β (fun t j=>le_of_lt (R'.tp (σ t) j)) (fun t=>R'.tm (σ t)) PA.block PB.block PA.val PB.val y PA.weight PB.weight
    (orth _ PA.orthW DA) (orth _ PB.orthW DB)
    (fun i j=>orth _ (fun k=>geo.2.2 _ (fg j) _ (yl j) k) (fun k=>DY k j) i)
    PA.mass PB.mass cap PA.limW PB.limW PA.limV PB.limV (fun i j=>Lτ _ _ (yl i j))
    with ok|⟨az,bz,dep⟩
  · exact Or.inl ⟨⟨τ,ts,a,b,A,B,apos,bpos,ag,bg,ba,fa,fb,α,β,
      (fun t i=>le_of_lt (L.tp (σ t) i)),(fun t i=>le_of_lt (R'.tp (σ t) i)),(fun t=>L.tm (σ t)),(fun t=>R'.tm (σ t)),
      (by simpa only [show 2+f-1=f+1 by omega] using ok)⟩⟩
  have rel : RelativeScoreTail (fun t=>dot (X t) (V t)) (fun t=>dot (xR t) (vR t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A B bg ba α β (fun t j=>le_of_lt (R'.tp (σ t) j)) (fun t=>R'.tm (σ t)) PA.block PB.block
  have nonzero (g : R) (x : Fin (n+7)→R) (mass : g+coordSize x=1) (z : g=0) : ∃ i,x i≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    rw [eq,z] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have an := nonzero _ _ PA.mass az
  have bn := nonzero _ _ PB.mass bz
  have bp : 0<dot PB.val PB.val := by
    obtain ⟨a,an⟩ := bn
    have nn := AwgnFieldProjection.dot_self_nonneg PB.val
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero PB.val (by grind only) a)
  let P6 := Fin.cases (motive:=fun _=>Fin (n+7)→R) PB.val J
  have P6i : CoordinateIndependent P6 :=
    independent_orthogonal_cons PB.val J bp DI (fun j=>(dot_comm _ _).trans (DB j))
  have P6w u j : dot (W0 u) (P6 j)=0 :=
    Fin.cases (motive:=fun j=>dot (W0 u) (P6 j)=0) (PB.orthW u) (DW u) j
  have cross : dot PA.val PB.val≤0 :=
    normalized_relative_pair_score_nonpositive _ xR vR wt vr K 0 0 _ _ rel
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (az ▸ PA.limW) (bz ▸ PB.limW) (by rw [AwgnFieldToolkit.zero_mul]) PA.limV PB.limV
  obtain ⟨r,rp,re⟩ := dependent_nonzero_nonacute_pair_opposed PA.val PB.val an bn cross dep
  have opp : PA.val=(fun j=> -(r*PB.val j)) := funext (fun j=>by have h:=re j;grind only)
  have ay u : dot PA.val (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ xR (fun t=>Z (τ t) (F u)) wt (fun _=>1) K 0 1 _ _
      (PA.block.external_relative _ (fg u) (fa u)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>by grind only) (az ▸ PA.limW) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      PA.limV (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u j))
  have by' u : dot PB.val (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ vR (fun t=>Z (τ t) (F u)) vr (fun _=>1) K 0 1 _ _
      (PB.block.external_relative _ (fg u) (fb u)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>by grind only) (bz ▸ PB.limW) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      PB.limV (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u j))
  have y0 u : dot PB.val (y u)=0 :=
    pair_opposite_polar_zero (y u) PB.val PA.val r rp
      (fun j=>by have h:=re j;grind only)
      (by rw [dot_comm];exact by' u) (by rw [dot_comm];exact ay u)
  obtain ⟨T,θ,θp,θm,rate,probe⟩ := aligned_historical_heads_opposed_retune L R0 time σ ss PA PB ag bg ai bi
    (fun u w=>Ne.symm (ba w u)) ⟨0,apos⟩ r rp az bz opp an bn P6i rel
  let χ := fun t=>t+T
  have cs : StrictSteps χ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) T
  right
  let ρ := fun t=>τ (χ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ χ ts cs
  let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  let AB := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have abm u : good (AB u) := Fin.addCases (motive:=fun u=>good (AB u))
    (fun u=>by simpa only [AB,Fin.addCases_left] using ag u)
    (fun u=>by simpa only [AB,Fin.addCases_right] using bg u) u
  have abf i u : F i≠AB u := Fin.addCases (motive:=fun u=>F i≠AB u)
    (fun u=>by simpa only [AB,Fin.addCases_left] using fa i u)
    (fun u=>by simpa only [AB,Fin.addCases_right] using fb i u) u
  have abi : Function.Injective AB := fin_join_injective_disjoint A B ai bi (fun a b=>Ne.symm (ba b a))
  have P6y j u : dot (P6 j) (y u)=0 :=
    Fin.cases (motive:=fun j=>dot (P6 j) (y u)=0) (y0 u) (fun j=>DY j u) j
  have terminal := prepared_single_merge_no_guards_terminalSevenResidual (d:=0) frρ ω v F y
    AB (by omega) abm abi fg abf (fun i j=>Lρ _ _ (yl i j)) P6 P6i P6w P6y
    (by omega) (fun i j=>Lρ _ _ (WL i j)) (fun t=>sp (ρ t))
    (fun D h=>Lρ _ _ (iw D h)) (fun D h j=>Lρ _ _ (iv D h j)) θ θp θm rate probe
  rcases terminal with ⟨a⟩|⟨δ,ds,ed⟩
  · obtain ⟨a⟩ := a
    exact Or.inl ⟨⟨(fun t=>ρ (a.σ t)),strict_steps_compose_sequences ρ a.σ rs a.ss,
      a.a,a.A,a.apos,a.ag,a.fa,a.θ,a.tp,a.tm,(by simpa only [show (1+f)-0=f+1 by omega] using a.score)⟩⟩
  · exact Or.inr ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,
    (by simpa only [show (1+f)-0=f+1 by omega] using ed)⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
