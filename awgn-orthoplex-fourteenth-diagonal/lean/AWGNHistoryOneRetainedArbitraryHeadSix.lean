import AWGNPreparedBlockFamilyNormalLine
import AWGNPreparedAndCenteredOpposedClosedSix
import AWGNHistoricalHeadAbsorbLastAndFinish
import AWGNTwoMacroSubtargetWitness
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNGuardFullNormalSpanning
import AWGNPreparedSingleMergeNoGuardsSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem history_one_retained_final_line_arbitrary_head_six {m n a b e f : Nat} {base : List (CentroidBlock m)}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (A : Fin a→CentroidBlock m) (apos : 0<a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (E : Fin e→Fin (n+6)→R)
    (act : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,B i∈base) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (bz : ∀ i,ω (B i)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (center : p.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) B s K H Q S G fr v p))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+b=5)
    (DI : CoordinateIndependent (joinVectors E (fun j : Fin b=>v (B j.succ))))
    (DW : ∀ i j,dot (W0 i) (joinVectors E (fun j : Fin b=>v (B j.succ)) j)=0)
    (Dp : ∀ i,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) p.val=0)
    (Dy : ∀ i j,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) (y j)=0)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSixResidual base Z F (f+1) := by
  classical
  let good := fun D=>D∈base
  obtain ⟨σ,ss,⟨head⟩⟩ := act.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let ar : Fin 2→Nat := Fin.cases a (fun _=>b+1)
  let atoms : (i : Fin 2)→Fin (ar i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i)→CentroidBlock m) A (fun _=>B)
  let α : Nat→(i : Fin 2)→Fin (ar i)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i)→R) (act.θ (σ t)) (fun _=>p.α (τ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (atoms i) (fun t=>α t i) := Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ _ _ _ _ _ (atoms i) (fun t=>α t i))
        head.block (fun _=>(p.rebase τ ts).asCrossBudget (fun t=>sp (τ t)))
  have gm i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) ag (fun _=>bg) i
  have fs j i : ∀ u,F j≠atoms i u := Fin.cases (motive:=fun i=>∀ u,F j≠atoms i u) (fa j) (fun _=>fb j) i
  have sep i j (ne : i≠j) : ∀ u w,atoms i u≠atoms j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w) (fun ne=>(ne rfl).elim) (fun _ _ u w=>Ne.symm (ba w u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w)
        (fun _=>ba) (fun j ne=>(ne (congrArg Fin.succ (Subsingleton.elim i j))).elim) j
  have ap t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (act.tp _ j)) (fun _ j=>le_of_lt (p.ap _ j)) i
  have am t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1) (act.tm _) (fun _=>p.am _) i
  let U := fun t i=>coordinates (fun j=>Z (τ t) (atoms i j)) (α t i)
  let res := fun t i=>orthogonalResidual (fun j=>W (τ t) ((prep i).p j)) ((prep i).hp t) (U t i)
  let wt := fun t i=>compactSiteWeight (fun _ : Fin 1=>res t i) 0
  let Ω : Fin 2→R := Fin.cases head.weight (fun _=>p.weight)
  let x : Fin 2→Fin (n+6)→R := Fin.cases head.val (fun _=>p.val)
  have mass i : Ω i+coordSize (x i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (x i)=1) head.mass (fun _=>p.mass) i
  have wlim i : RealConverges (fun t=>wt t i) (Ω i) := Fin.cases (motive:=fun i=>RealConverges (fun t=>wt t i) (Ω i))
    head.limW (fun _=>Lτ _ _ p.weightL) i
  have xlim i j : RealConverges (fun t=>wt t i*res t i j) (x i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>wt t i*res t i j) (x i j)) (head.limV j) (fun _=>Lτ _ _ (p.valL j)) i
  let T := fun j : Fin b=>v (B j.succ)
  let D := joinVectors E T
  let E5 := fun j : Fin 5=>D (Fin.cast dim.symm j)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have wX i j : dot (W0 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (W0 j) (x i)=0) (head.orthW j) (fun _=>p.Wval j) i
  have hB j : dot (v (B j)) head.val=0 := head.orthogonalPositiveCore B bg bz ba l lp lz j
  have hD j : dot (D j) head.val=0 := Fin.addCases (motive:=fun j=>dot (D j) head.val=0)
    (fun j=>by simpa only [D,joinVectors,Fin.addCases_left] using head.orthE j)
    (fun j=>by simpa only [D,T,joinVectors,Fin.addCases_right] using hB j.succ) j
  have xD i j : dot (E5 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (E5 j) (x i)=0)
    (hD _) (fun _=>Dp _) i
  have yW i j : dot (W0 j) (y i)=0 := geo.2.2 _ (fg i) _ (yl i) j
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  rcases prepared_block_family_normal_line_routes ar (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
    (fun t=>sp (τ t)) atoms gm sep α ap am prep F fg fs cap y (fun i j=>Lτ _ _ (yl i j)) W0 E5
    geo.1 (independent_rows_cast dim.symm _ DI) (fun i j=>DW i _) Ω x mass wX yW xD (fun i j=>Dy _ i) (by omega) wlim xlim
    with ok|⟨i,j,ij,iz,jz,⟨c,cp,ce⟩,rel,_other,y0⟩
  · refine Or.inl ⟨⟨τ,ts,a,b+1,A,B,apos,by omega,ag,bg,ba,fa,fb,(fun t=>act.θ (σ t)),(fun t=>p.α (τ t)),
      (fun t i=>le_of_lt (act.tp _ i)),(fun t i=>le_of_lt (p.ap _ i)),(fun t=>act.tm _),(fun t=>p.am _),?_⟩⟩
    let C : Nat→Fin 2→Fin (n+6)→R := fun t=>Fin.cases (motive:=fun _=>Fin (n+6)→R) (coordinates (fun i=>Z (τ t) (A i)) (act.θ (σ t)))
      (fun _ : Fin 1=>coordinates (fun i=>Z (τ t) (B i)) (p.α (τ t)))
    have eq t : U t=C t := by
      funext i
      exact Fin.cases (motive:=fun i=>U t i=C t i) rfl (fun _=>rfl) i
    let Raw (ζ : Nat→Fin 2→Fin (n+6)→R) : Nat→Fin (2+f)→Fin (n+6)→R := fun t=>
      Fin.addCases (motive:=fun _=>Fin (n+6)→R) (ζ t) (fun j=>Z (τ t) (F j))
    have eq' : Raw U=Raw C := congrArg Raw (funext eq)
    change HasTargetDotEdges (1+f) (Raw U) at ok
    change HasTargetDotEdges (f+1) (Raw C)
    rw [←eq',Nat.add_comm f 1]
    exact ok
  have orient : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
    have t : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
    rcases t i with rfl|rfl <;> rcases t j with rfl|rfl
    · exact (ij rfl).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (ij rfl).elim
  have finish (c : R) (cp : 0<c) (wz : head.weight=0) (pz : p.weight=0)
      (opp : head.val=(fun j=> -(c*p.val j)))
      (rel': RelativeScoreTail (fun t=>dot (U t 0) (U t 1)) (fun t=>dot (res t 0) (res t 1)) K) :
      OneMacroTerminalSixResidual base Z F (f+1) := by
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
    let P6 : Fin ((e+b)+1)→Fin (n+6)→R := Fin.cases q D
    have P6i : CoordinateIndependent P6 := independent_orthogonal_cons q D qp DI (fun j=>(dot_comm _ _).trans (Dp j))
    have P6w u j : dot (W0 u) (P6 j)=0 :=
      Fin.cases (motive:=fun j=>dot (W0 u) (P6 j)=0) (p.Wval u) (DW u) j
    obtain ⟨rates⟩ := center pz
    obtain ⟨χ,cs,θ,θp,θm,rate,probe⟩ := prepared_and_centered_opposed_retune_six W W0 Z o good s K H Q S G K0 sp fr
      A ag ai ⟨0,apos⟩ E act B bg bi (fun u j=>Ne.symm (ba j u)) v p pz rates σ ss (fun t=>wt t 0)
      (fun _=>compact_weight_positive _ _) (fun t=>res t 0) (wz ▸ head.limW) head.val c cp opp xn P6i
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
    have ylρ u j : RealConverges (fun t=>Z (ρ t) (F u) j) 0 := by
      rw [←congrFun (y0 u).1 j]
      exact Lρ _ _ (yl u j)
    have terminal := prepared_single_merge_no_guards_terminalSixResidual (d:=0) frρ ω v F (fun _ _=>0)
      AB (by omega) abm abi fg abf ylρ P6 P6i P6w
      (fun j u=>AwgnFieldProjection.dot_zero_right _)
      (by omega) (fun i j=>Lρ _ _ (WL i j)) (fun t=>sp (ρ t))
      (fun D h=>Lρ _ _ (iw D h)) (fun D h j=>Lρ _ _ (iv D h j)) θ θp θm rate probe
    rcases terminal with ⟨a⟩|⟨δ,ds,ed⟩
    · obtain ⟨a⟩ := a
      exact Or.inl ⟨⟨(fun t=>ρ (a.σ t)),strict_steps_compose_sequences ρ a.σ rs a.ss,
        a.a,a.A,a.apos,a.ag,a.fa,a.θ,a.tp,a.tm,(by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using a.score)⟩⟩
    · exact Or.inr ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,
      (by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using ed)⟩
  refine Or.inr ?_
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact finish c cp iz jz (funext (fun a=>by have h:=ce a;change head.val a+c*p.val a=0 at h;grind only)) rel
  · apply finish (1/c) (inverse_positive_of_positive _ cp) jz iz ?_ (relative_score_tail_swap_dot _ _ _ _ K rel)
    funext a
    have e := ce a
    change p.val a+c*head.val a=0 at e
    have h := awgn_normalize_quad c 1 0 0 (head.val a) (p.val a) 0 0 cp
        (by rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul];grind only)
    rw [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at h
    grind only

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
