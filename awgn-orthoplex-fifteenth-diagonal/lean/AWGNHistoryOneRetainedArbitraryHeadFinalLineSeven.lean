import AWGNTwoPreparedCompactDimTargets
import AWGNPreparedAndCenteredOpposedRetuneSeven
import AWGNPreparedSponsorNoReturn
import AWGNTwoMacroSubtargetWitness
import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNPreparedSingleMergeNoGuardsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem history_one_retained_final_line_arbitrary_head_seven {m n a b e f : Nat} {base : List (CentroidBlock m)}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (A : Fin a→CentroidBlock m) (apos : 0<a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (E : Fin e→Fin (n+7)→R)
    (act : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,B i∈base) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (bz : ∀ i,ω (B i)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (center : p.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v p))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+b=6)
    (DI : CoordinateIndependent (joinVectors E (fun j : Fin b=>v (B j.succ))))
    (DW : ∀ i j,dot (W0 i) (joinVectors E (fun j : Fin b=>v (B j.succ)) j)=0)
    (Dp : ∀ i,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) p.val=0)
    (Dy : ∀ i j,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) (y j)=0)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  classical
  let good := fun D=>D∈base
  obtain ⟨σ,ss,⟨head⟩⟩ := act.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let pc := p.rebase τ ts
  let keep := pc.asPrepared (fun t=>sp (τ t))
  let α := fun t=>act.θ (σ t)
  let X := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (pc.α t)
  let xR := fun t=>orthogonalResidual (fun j=>W (τ t) (head.block.p j)) (head.block.hp t) (X t)
  let vR := fun t=>orthogonalResidual (fun j=>W (τ t) (keep.p j)) (keep.hp t) (V t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>xR t) 0
  let vr := fun t=>compactSiteWeight (fun _ : Fin 1=>vR t) 0
  let T := fun j : Fin b=>v (B j.succ)
  let D := joinVectors E T
  let N := joinVectors W0 D
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 DI DW
  have hB j : dot (v (B j)) head.val=0 := head.orthogonalPositiveCore B bg bz ba l lp lz j
  have hD j : dot (D j) head.val=0 := Fin.addCases (motive:=fun j=>dot (D j) head.val=0)
    (fun j=>by simpa only [D,joinVectors,Fin.addCases_left] using head.orthE j)
    (fun j=>by simpa only [D,T,joinVectors,Fin.addCases_right] using hB j.succ) j
  have orth (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zd : ∀ i,dot (D i) z=0) i :
      dot (N i) z=0 := Fin.addCases (motive:=fun j=>dot (N j) z=0)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_left] using zw j)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_right] using zd j) i
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have d2 : (n+(e+b))+1=n+7 := by omega
  rcases two_prepared_compact_dim_targets d2 N NI
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) A B F bg fg ba fa fb
    α pc.α (fun t j=>le_of_lt (pc.ap t j)) pc.am head.block keep head.val pc.val y head.weight pc.weight
    (orth _ head.orthW hD) (orth _ p.Wval Dp)
    (fun i j=>orth _ (fun k=>geo.2.2 _ (fg j) _ (yl j) k) (fun k=>Dy k j) i)
    head.mass pc.mass cap head.limW pc.weightL head.limV pc.valL (fun i j=>Lτ _ _ (yl i j))
    with ok|⟨wz,pz,dep⟩
  · exact Or.inl ⟨⟨τ,ts,a,b+1,A,B,apos,by omega,ag,bg,ba,fa,fb,α,pc.α,
      (fun t i=>le_of_lt (act.tp _ i)),(fun t i=>le_of_lt (pc.ap _ i)),(fun t=>act.tm _),pc.am,
      (by simpa only [show 2+f-1=f+1 by omega] using ok)⟩⟩
  have rel : RelativeScoreTail (fun t=>dot (X t) (V t)) (fun t=>dot (xR t) (vR t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A B bg ba α pc.α (fun t j=>le_of_lt (pc.ap t j)) pc.am head.block keep
  have hN : ∃ j,head.val j≠0 := by
    have h : coordSize head.val=1 := by simpa only [wz,AwgnFieldToolkit.zero_add] using head.mass
    apply Classical.byContradiction
    intro none
    have zz : head.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>none ⟨j,e⟩))
    rw [zz] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    exact Lean.Grind.Field.zero_ne_one h
  have cross : dot head.val p.val≤0 :=
    normalized_relative_pair_score_nonpositive _ xR vR wt vr K 0 0 _ _ rel
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wz ▸ head.limW) (pz ▸ pc.weightL) (by rw [AwgnFieldToolkit.zero_mul]) head.limV pc.valL
  obtain ⟨c,cp,opp⟩ := dependent_nonzero_nonacute_pair_opposed head.val p.val hN
    (physical_covering_val_nonzero_of_weight_zero p pz) cross dep
  have hy u : dot head.val (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ xR (fun t=>Z (τ t) (F u)) wt (fun _=>1) K 0 1 _ _
      (head.block.external_relative _ (fg u) (fa u)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>by grind only) (wz ▸ head.limW) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      head.limV (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u j))
  have py u : dot p.val (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ vR (fun t=>Z (τ t) (F u)) vr (fun _=>1) K 0 1 _ _
      (keep.external_relative _ (fg u) (fb u)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>by grind only) (pz ▸ pc.weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      pc.valL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lτ _ _ (yl u j))
  have y0 u : dot p.val (y u)=0 :=
    pair_opposite_polar_zero (y u) p.val head.val c cp
      (fun j=>by have h:=opp j;grind only)
      (by rw [dot_comm];exact py u) (by rw [dot_comm];exact hy u)
  have finish (c : R) (cp : 0<c) (wz : head.weight=0) (pz : p.weight=0)
      (opp : head.val=(fun j=> -(c*p.val j)))
      (rel': RelativeScoreTail (fun t=>dot (X t) (V t)) (fun t=>dot (xR t) (vR t)) K) :
      OneMacroTerminalSevenResidual base Z F (f+1) := by
    let q := p.val
    obtain ⟨j,qn⟩ := physical_covering_val_nonzero_of_weight_zero p pz
    have qp : 0<dot q q := by
      have H := AwgnFieldProjection.dot_self_nonneg q
      apply Classical.byContradiction
      intro bad
      exact qn (AwgnFieldProjection.dot_self_eq_zero q (by grind only) j)
    have xn : ∃ j,head.val j≠0 := by
      refine ⟨j,?_⟩
      rw [congrFun opp j]
      intro no
      have h := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
      have eq := congrArg (fun w:R=>w*(1/c)) no
      change q j≠0 at qn
      grind only
    let P6 : Fin ((e+b)+1)→Fin (n+7)→R := Fin.cases q D
    have P6i : CoordinateIndependent P6 := independent_orthogonal_cons q D qp DI (fun j=>(dot_comm _ _).trans (Dp j))
    have P6w u j : dot (W0 u) (P6 j)=0 :=
      Fin.cases (motive:=fun j=>dot (W0 u) (P6 j)=0) (p.Wval u) (DW u) j
    obtain ⟨rates⟩ := center pz
    obtain ⟨χ,cs,θ,θp,θm,rate,probe⟩ := prepared_and_centered_opposed_retune_seven W W0 Z o good s K H Q S G K0 sp fr
      A ag ai ⟨0,apos⟩ E act B bg bi (fun u j=>Ne.symm (ba j u)) v p pz rates σ ss wt
      (fun _=>compact_weight_positive _ _) xR (wz ▸ head.limW) head.val c cp opp xn P6i
      head.limV head.global rel'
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
      Fin.cases (motive:=fun j=>dot (P6 j) (y u)=0) (y0 u) (fun j=>Dy j u) j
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
  exact Or.inr (finish c cp wz pz (funext (fun j=>by have e:=opp j;grind only)) rel)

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
