import AWGNHistoryOneRetainedFinalLineSix
import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem aligned_two_history_arbitrary_arity_no_spare_terminal_six {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+6)→R} {D : Fin h→Fin (n+6)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (apos : 0<a) (bpos : 0<b)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=5)
    (DI : CoordinateIndependent (joinVectors E D))
    (DW : ∀ i j,dot (W0 i) (joinVectors E D j)=0)
    (DA : ∀ i,dot (joinVectors E D i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E D i) PB.val=0)
    (DY : ∀ i j,dot (joinVectors E D i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSixResidual base Z F (f+1) := by
  classical
  let good := fun D=>D∈base
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let ar : Fin 2→Nat := Fin.cases a (fun _=>b)
  let atoms : (i : Fin 2)→Fin (ar i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i)→CentroidBlock m) A (fun _=>B)
  let α : Nat→(i : Fin 2)→Fin (ar i)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i)→R) (L.θ (σ t)) (fun _=>R'.θ (σ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (atoms i) (fun t=>α t i) := Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ _ _ _ _ _ (atoms i) (fun t=>α t i))
        PA.block (fun _=>PB.block)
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
    (fun j=>le_of_lt (L.tp _ j)) (fun _ j=>le_of_lt (R'.tp (σ t) j)) i
  have am t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1) (L.tm _) (fun _=>R'.tm (σ t)) i
  let U := fun t i=>coordinates (fun j=>Z (τ t) (atoms i j)) (α t i)
  let res := fun t i=>orthogonalResidual (fun j=>W (τ t) ((prep i).p j)) ((prep i).hp t) (U t i)
  let wt := fun t i=>compactSiteWeight (fun _ : Fin 1=>res t i) 0
  let Ω : Fin 2→R := Fin.cases PA.weight (fun _=>PB.weight)
  let x : Fin 2→Fin (n+6)→R := Fin.cases PA.val (fun _=>PB.val)
  have mass i : Ω i+coordSize (x i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (x i)=1) PA.mass (fun _=>PB.mass) i
  have wlim i : RealConverges (fun t=>wt t i) (Ω i) := Fin.cases (motive:=fun i=>RealConverges (fun t=>wt t i) (Ω i))
    PA.limW (fun _=>PB.limW) i
  have xlim i j : RealConverges (fun t=>wt t i*res t i j) (x i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>wt t i*res t i j) (x i j)) (PA.limV j) (fun _=>PB.limV j) i
  let J := joinVectors E D
  let E5 := fun j : Fin 5=>J (Fin.cast dim.symm j)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have xW i j : dot (W0 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (W0 j) (x i)=0) (PA.orthW j) (fun _=>PB.orthW j) i
  have xE i j : dot (E5 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (E5 j) (x i)=0) (DA _) (fun _=>DB _) i
  have yW i j : dot (W0 j) (y i)=0 := geo.2.2 _ (fg i) _ (yl i) j
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  rcases prepared_block_family_normal_line_routes ar (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
    (fun t=>sp (τ t)) atoms gm sep α ap am prep F fg fs cap y (fun i j=>Lτ _ _ (yl i j)) W0 E5
    geo.1 (independent_rows_cast dim.symm _ DI) (fun i j=>DW i _) Ω x mass xW yW xE (fun i j=>DY _ i) (by omega) wlim xlim
    with ok|⟨i,j,ij,iz,jz,⟨c,cp,ce⟩,rel,_other,y0⟩
  · refine Or.inl ⟨⟨τ,ts,a,b,A,B,apos,bpos,ag,bg,ba,fa,fb,(fun t=>L.θ (σ t)),(fun t=>R'.θ (σ t)),
      (fun t i=>le_of_lt (L.tp _ i)),(fun t i=>le_of_lt (R'.tp (σ t) i)),(fun t=>L.tm _),(fun t=>R'.tm (σ t)),?_⟩⟩
    let C : Nat→Fin 2→Fin (n+6)→R := fun t=>Fin.cases (motive:=fun _=>Fin (n+6)→R) (coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t)))
      (fun _ : Fin 1=>coordinates (fun i=>Z (τ t) (B i)) (R'.θ (σ t)))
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
  have az : PA.weight=0 := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iz
    · exact jz
  have bz : PB.weight=0 := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact jz
    · exact iz
  have nonzero (g : R) (x : Fin (n+6)→R) (mass : g+coordSize x=1) (z : g=0) : ∃ i,x i≠0 := by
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
  let P6 := Fin.cases (motive:=fun _=>Fin (n+6)→R) PB.val J
  have P6i : CoordinateIndependent P6 :=
    independent_orthogonal_cons PB.val J bp DI (fun j=>(dot_comm _ _).trans (DB j))
  have P6w u j : dot (W0 u) (P6 j)=0 :=
    Fin.cases (motive:=fun j=>dot (W0 u) (P6 j)=0) (PB.orthW u) (DW u) j
  have cancel : PositivePairCancellation PA.val PB.val := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,c,by grind only,cp,fun a=>by simpa only [Lean.Grind.Semiring.one_mul,x,Fin.cases_zero,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using ce a⟩
    · exact positive_pair_cancellation_reverse ⟨1,c,by grind only,cp,fun a=>by simpa only [Lean.Grind.Semiring.one_mul,x,Fin.cases_zero,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using ce a⟩
  obtain ⟨r,rp,re⟩ := positive_pair_ratio cancel
  have opp : PA.val=(fun j=> -(r*PB.val j)) := funext (fun j=>by have h:=re j;grind only)
  have rel' : RelativeScoreTail (fun t=>dot (U t 0) (U t 1)) (fun t=>dot (res t 0) (res t 1)) K := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rel
    · exact relative_score_tail_swap_dot _ _ _ _ K rel
  obtain ⟨T,θ,θp,θm,rate,probe⟩ := aligned_historical_heads_opposed_retune L R0 time σ ss PA PB ag bg ai bi
    (fun u w=>Ne.symm (ba w u)) ⟨0,apos⟩ r rp az bz opp an bn P6i rel'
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
