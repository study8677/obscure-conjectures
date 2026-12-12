import AWGNSixteenthThreeHistoryLineMergedFullSpan
import AWGNSixteenthRetunedPlaneHistoryCoverPair

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}

set_option maxHeartbeats 20000000 in
theorem D16ThreeHistoryResidualLinePacket.finish_one_history_raw_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u : Fin d) (β : R) (bp : 0<β) (xz : (J.X i).weight=0)
    
    (opp : (J.X i).val=(fun a=> -(β*(v (B.D (D₀ u))) a)))
    (py : ∀ a,dot (v (B.D (D₀ u))) (y a)=0)
    (pj : dot (v (B.D (D₀ u))) (J.X j).val=0)
    (pk : dot (v (B.D (D₀ u))) (J.X k).val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let b := D₀ u
  let p := v (B.D b)
  have pp : 0<dot p p := by
    let j := Fin.natAdd B.q b
    have g : B.compactWeightsEight P j=0 := Fin.addCases_right _
    obtain ⟨a,e⟩ := B.compact_head_weight_zero_nonzero_eight P j g
    have h : p a≠0 := by simpa only [p,j,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right] using e
    have h0 := AwgnFieldProjection.dot_self_nonneg p
    apply Classical.byContradiction
    intro n
    exact h (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  obtain ⟨_,L,_⟩ := (J.X i).activateRemainingGuardOnSampledBaseEight J.ss P.WL K0 sp (J.ag i) (J.ai i) (J.ei i) (J.ew i)
    (B.D b) (B.dm b) (J.da u i) (B.dz b) pp (J.ed i u) β bp xz opp P.iw P.iv
  let ρ t := (J.L i).σ (J.σ t)
  have ts : StrictSteps ρ := strict_steps_compose_sequences (J.L i).σ J.σ (J.L i).ss J.ss
  let Q := P.rebase ρ ts
  let M := appendReservedOwner (J.A i) (B.D b)
  let H := joinVectors (J.E i) (fun _ : Fin 1=>p)
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,append_reserved_owner_left] using J.ag i a)
    (fun _=>by simpa only [M,append_reserved_owner_right] using B.dm b) a
  have mi : Function.Injective M :=
    append_reserved_owner_injective (J.A i) (B.D b) (J.ai i) (fun a=>Ne.symm (J.da u i a))
  have sep (c : Fin B.q) (apart : ∀ a b,B.A c a≠(J.A i) b) a z : B.A c a≠M z := Fin.addCases
    (motive:=fun z=>B.A c a≠M z)
    (fun z=>by simpa only [M,append_reserved_owner_left] using apart a z)
    (fun z=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.da b c a)) z
  have fa a z : B.F a≠M z := Fin.addCases (motive:=fun z=>B.F a≠M z)
    (fun z=>by simpa only [M,append_reserved_owner_left] using J.fa a i z)
    (fun z=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.df b a)) z
  have L' : ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) Q.o (fun D=>D∈base)
      (fun t=>s (ρ t)) K Q.H Q.Q Q.S Q.G Q.frame M H := L
  have site r (ne : i≠r) a z : J.A r a≠M z := Fin.addCases (motive:=fun z=>J.A r a≠M z)
    (fun z=>by simpa only [M,append_reserved_owner_left] using J.sep r i ne.symm a z)
    (fun z=>by simpa only [M,append_reserved_owner_right] using Ne.symm (J.da u r a)) z
  exact J.finish_merged_last_axis_eight (H:=H) sp yl i j k ij ik jk p pp (J.nD u) py pj pk mg mi fa
    (site j ij) (site k ik)
    (fun a=>⟨Fin.castAdd 1 a,Fin.addCases_left _⟩) ⟨Fin.natAdd (J.er i) 0,Fin.addCases_right _⟩
    (fun c=> (J.protect c).elim (fun h=>Or.inl (sep c (fun a b=>h a i b))) (fun h=>Or.inr (Or.inr h))) L'

set_option maxHeartbeats 23000000 in
theorem D16ThreeHistoryResidualLinePacket.finish_one_history_cover_eight
    (J : D16ThreeHistoryResidualLinePacket P y C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u : Fin q) (β : R) (bp : 0<β) (xz : (J.X i).weight=0)
    (pz : (P.cov (C u)).pk.weight=0)
    (opp : (J.X i).val=(fun a=> -(β*((P.cov (C u)).pk.val) a)))
    (py : ∀ a,dot ((P.cov (C u)).pk.val) (y a)=0)
    (pj : dot ((P.cov (C u)).pk.val) (J.X j).val=0)
    (pk : dot ((P.cov (C u)).pk.val) (J.X k).val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let c := C u
  let p := (P.cov c).pk
  have ep := J.ec i u
  have et := J.et i u
  let T (i : Fin (B.k c)) := v (B.A c i.succ)
  let D : Fin 0→CentroidBlock m := Fin.elim0
  let H' : Fin (((J.er i)+B.k c)+1)→Fin (n+8)→R := Fin.cases p.val (joinVectors (J.E i) T)
  let H := joinVectors H' (fun i=>v (D i))
  let M := entryJoin3 (J.A i) (B.A c) D
  let ρ t := (J.L i).σ (J.σ t)
  have st := strict_steps_compose_sequences (J.L i).σ J.σ (J.L i).ss J.ss
  have pp : 0<dot p.val p.val := by
    obtain ⟨i,e⟩ := physical_covering_val_nonzero_of_weight_zero p pz
    have nn:=AwgnFieldProjection.dot_self_nonneg p.val
    apply Classical.byContradiction
    intro no
    exact e (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) i)
  have hi' : CoordinateIndependent H' :=
    independent_orthogonal_cons _ _ pp
      (AwgnFieldProjection.independent_orthogonal_join _ _ (J.ei i) (B.tail_independent c) et)
      (fun a=>Fin.addCases (motive:=fun a=>dot p.val (joinVectors (J.E i) T a)=0)
        (fun a=>by simpa only [joinVectors,Fin.addCases_left] using (dot_comm _ _).trans (ep a))
        (fun a=>by simpa only [T,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (p.Aval a.succ)) a)
  have hi : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _ hi'
    (fun _ _ i=>Fin.elim0 i) (fun _ i=>Fin.elim0 i)
  have tw a b : dot (P.W0 a) (T b)=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am c b.succ) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am c b.succ)) a
  have hw a b : dot (P.W0 a) (H b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
    (fun b=>by
      simp only [H,joinVectors,Fin.addCases_left]
      exact Fin.cases (motive:=fun b=>dot (P.W0 a) (H' b)=0) (p.Wval a)
        (fun c=>Fin.addCases (motive:=fun c=>dot (P.W0 a) (joinVectors (J.E i) T c)=0)
          (fun c=>by simpa only [joinVectors,Fin.addCases_left] using J.ew i a c)
          (fun c=>by simpa only [joinVectors,Fin.addCases_right] using tw a c) c) b)
    (fun i=>Fin.elim0 i) b
  have anti : (J.X i).val=(fun a=> -(β*p.val a+coordinates (fun k=>v (D k)) (fun i=>Fin.elim0 i) a)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using opp
  have xn : ∃ a,(J.X i).val a≠0 := by
    apply Classical.byContradiction
    intro no
    have q : (J.X i).val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have h:=(J.X i).mass
    rw [xz,q] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  obtain ⟨rates⟩ := (P.cov c).centered P.WL P.frame (B.am c) pz (B.lp c) (B.lm c) (B.lz c)
    (fun a=>P.iv _ (B.am c a))
  obtain ⟨L⟩ := historical_centered_head_guard_family_calibrated_stage_sampled_eight (J.L i) J.σ J.ss (J.X i) p rates
    Fin.succ (fun _=>rfl) (J.ag i) (B.am c) (J.ai i) (B.ai c) (fun a b=>Ne.symm (J.ca u i b a))
    D (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
    (fun i=>Fin.elim0 i) 0 0 K0 sp P.WL P.iw P.iv β (fun i=>Fin.elim0 i) bp (fun i=>Fin.elim0 i)
    xz pz anti xn hi hw
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>Fin.addCases (motive:=fun a=>M (Fin.castAdd 0 a)∈base)
      (fun a=>by simpa only [M,entryJoin3_left] using J.ag i a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.am c a) a)
    (fun i=>Fin.elim0 i) a
  have mi : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint (J.A i) (B.A c) (J.ai i) (B.ai c) (fun a b=>Ne.symm (J.ca u i b a)))
    (fun i=>Fin.elim0 i) (fun _ i=>Fin.elim0 i)
  let Q := P.rebase ρ st
  let arity := (((J.ar i)+1)+(B.k c+1))+0
  let u₀ := arity-1
  have ue : arity=u₀+1 := by dsimp [arity,u₀];omega
  let M₀ (i : Fin (u₀+1)) := M (Fin.cast ue.symm i)
  have L₀ : ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) Q.o (fun D=>D∈base)
      (fun t=>s (ρ t)) K Q.H Q.Q Q.S Q.G Q.frame M₀ H := L.castSites ue
  have mg₀ (i : Fin (u₀+1)) : M₀ i∈base := mg _
  have mi₀ : Function.Injective M₀ := fun _ _ e=>Fin.ext (congrArg (fun i : Fin arity=>i.val) (mi e))
  have sep₀ (k : Fin B.q) (ne : k≠c) (old : ∀ a b,B.A k a≠(J.A i) b) a z : B.A k a≠M z :=
    Fin.addCases (motive:=fun z=>B.A k a≠M z)
      (fun z=>Fin.addCases (motive:=fun z=>B.A k a≠M (Fin.castAdd 0 z))
        (fun i=>by simpa only [M,entryJoin3_left] using old a i)
        (fun i=>by simpa only [M,entryJoin3_middle] using B.dis k c ne a i) z) (fun i=>Fin.elim0 i) z
  have fa a z : B.F a≠M z := Fin.addCases (motive:=fun z=>B.F a≠M z)
    (fun z=>Fin.addCases (motive:=fun z=>B.F a≠M (Fin.castAdd 0 z))
      (fun b=>by simpa only [M,entryJoin3_left] using J.fa a i b)
      (fun b=>by simpa only [M,entryJoin3_middle] using B.fa a c b) z) (fun z=>Fin.elim0 z) z
  have site r (ne : i≠r) a z : J.A r a≠M z := Fin.addCases (motive:=fun z=>J.A r a≠M z)
    (fun z=>Fin.addCases (motive:=fun z=>J.A r a≠M (Fin.castAdd 0 z))
      (fun b=>by simpa only [M,entryJoin3_left] using J.sep r i ne.symm a b)
      (fun b=>by simpa only [M,entryJoin3_middle] using Ne.symm (J.ca u r b a)) z) (fun z=>Fin.elim0 z) z
  have protect t : (∀ a b,B.A t a≠M₀ b) ∨
      ((∀ a : Fin (B.k t),∃ b,H b=v (B.A t a.succ)) ∨
        (∀ a : Fin (B.k t),(∃ r b,J.E r b=v (B.A t a.succ)))) := by
    by_cases eq : t=c
    · subst t
      exact Or.inr (Or.inl (fun a=>⟨Fin.castAdd 0 (Fin.natAdd (J.er i) a).succ,by
        simp only [H,H',T,joinVectors,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]⟩))
    · rcases J.protect t with h|h
      · exact Or.inl (fun a b=>sep₀ t eq (fun a b=>h a i b) a _)
      · exact Or.inr (Or.inr h)
  exact J.finish_merged_last_axis_eight (H:=H) sp yl i j k ij ik jk p.val pp (J.nC u) py pj pk mg₀ mi₀
    (fun a b=>fa a _) (fun a b=>site j ij a _) (fun a b=>site k ik a _)
    (fun a=>⟨Fin.castAdd 0 (Fin.castAdd (B.k c) a).succ,by
      simp only [H,H',joinVectors,Fin.addCases_left,Fin.cases_succ]⟩)
    ⟨Fin.castAdd 0 0,by simp only [H,H',joinVectors,Fin.addCases_left,Fin.cases_zero]⟩ protect L₀

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
