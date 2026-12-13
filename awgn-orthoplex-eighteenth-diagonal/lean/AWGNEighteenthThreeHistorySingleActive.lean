import AWGNEighteenthThreeHistoryRankBookkeeping
import AWGNEighteenthThreeHistoryGuardResidual
import AWGNEighteenthSingleHeadSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

structure HistoryGuardPiece_d18 {m n f : Nat} {base : List (CentroidBlock m)}
    {Z : Nat→CentroidBlock m→Fin (n+9)→R} {F : Fin f→CentroidBlock m}
    (P : TwoHistoryGuardContext_d18 base Z F) where
  a : Nat
  e : Nat
  apos : 0<a
  A : Fin a→CentroidBlock m
  E : Fin e→Fin (n+9)→R
  L : P.Stage A E
  oL : L.ExteriorOrthogonal_d18 P.W0 P.ω P.v
  ag : ∀ i,A i∈base
  ai : Function.Injective A
  EI : CoordinateIndependent E
  EW : ∀ i j,dot (P.W0 i) (E j)=0

set_option maxHeartbeats 36000000 in
theorem ThreeHistoryGuardState_d18.single_active_descend_d18
    {m n f g budget : Nat} {base : List (CentroidBlock m)}
    {Z : Nat→CentroidBlock m→Fin (n+9)→R} {F : Fin f→CentroidBlock m}
    {P : TwoHistoryGuardContext_d18 base Z F}
    (S : ThreeHistoryGuardState_d18 P g budget) {σ : Nat→Nat} (ss : StrictSteps σ)
    (X : ∀ i,HistoricalCompactOn ((S.L i).withExactScheduleSix (S.L 0).σ (S.time i)) P.W0 P.ω P.v σ)
    (w : InitialCircuitWeightPartition_d18 (fun i=>(X i).val) (fun k=>P.v (S.D k)) P.y (fun i=>(X i).weight))
    (i : Fin 3) (ip : 0<w.a i) (off : ∀ j,j≠i→w.a j=0) :
    ∃ e : Nat,e<g ∧ Nonempty (ThreeHistoryGuardState_d18 P e budget) := by
  classical
  have z : (X i).weight=0 := w.poised i ip
  let Y : HistoricalCompactOn (S.L i) P.W0 P.ω P.v σ :=
    (X i).reindexAlignedStageSix id (fun t=>Nat.lt_succ_self t) (funext (fun t=>S.time i (σ t))) rfl
  obtain ⟨c,e,ce,cp,Take,Keep,Ti,Ki,TK,Tp,Kz,r,rp,opp⟩ :=
    w.single_head_support i ip off ((X i).val_ne_zero_of_weight_zero_d18 z)
  let D j := S.D (Take j)
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) (S.A i) D
  let E' := joinVectors (S.E i) (fun k=>P.v (D k))
  obtain ⟨q,L,clk,oL,ag,ai,ei,ew⟩ := (S.L i).append_opposed_guard_family_d18
    (S.oL i) (S.ag i) (S.ai i) (S.EI i) (fun a b=>S.EW a i b) D
    (fun k=>S.dg (Take k)) (fun k=>S.dz (Take k)) (fun k a=>S.da (Take k) i a)
    (fun _ _ h=>Ti (S.di h))
    (independent_injective_owner_subframe _ S.DI Take (fun _ _ h=>Ti h))
    (fun a k=>S.ED i a (Take k)) P.K0 P.sp P.WL P.iw P.iv σ ss Y r rp z opp
  let δ t := σ (t+q)
  have ds : StrictSteps δ := strict_steps_compose_sequences σ (fun t=>t+q) ss
    (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) q)
  let Active : HistoryGuardPiece_d18 P :=
    ⟨S.a i+c,S.e i+c,(by have h:=S.apos i;omega),A',E',L,oL,ag,ai,ei,ew⟩
  let Old (k : Fin 3) : HistoryGuardPiece_d18 P :=
    ⟨S.a k,S.e k,S.apos k,S.A k,S.E k,(S.L k).alongSevenResidual δ ds,
      ActivatedSimplexGuards.exterior_orthogonal_of_sample_clock_d18 (L:=S.L k) (S.oL k) δ ds (fun _=>rfl),
      S.ag k,S.ai k,S.EI k,(fun a b=>S.EW a k b)⟩
  let G (k : Fin 3) := if k=i then Active else Old k
  have ga : G i=Active := by simp only [G,ite_true]
  have go k (ne : k≠i) : G k=Old k := by simp only [G,ne,ite_false]
  have time k t : (G k).L.σ t=(S.L 0).σ (δ t) := by
    by_cases eq : k=i
    · subst k
      rw [ga];exact (clk t).trans (S.time i (δ t))
    · rw [go k eq];exact S.time k (δ t)
  have er k : (G k).e=if i=k then S.e k+c else S.e k := by
    by_cases h : k=i
    · subst k;rw [ga,ite_eq_left rfl]
    · rw [go k h,ite_eq_right (Ne.symm h)]
  have dims : flatFamilySize 3 (fun k=>(G k).e)+e+budget=9 := by
    have q := congrArg (flatFamilySize 3) (funext er)
    rw [q,flat_family_size_three_replace_d18]
    have h:=S.dim;omega
  have dsep j a : S.D (Keep j)≠A' a := Fin.addCases
    (motive:=fun a=>S.D (Keep j)≠A' a)
    (fun a=>by simpa only [A',Fin.addCases_left] using S.da (Keep j) i a)
    (fun l=>by
      change S.D (Keep j)≠Fin.addCases (S.A i) D (Fin.natAdd (S.a i) l)
      rw [Fin.addCases_right]
      exact fun h=>TK l j (S.di h.symm)) a
  have sepOther k (ne : k≠i) (p : Fin (S.a k)) a : S.A k p≠A' a := Fin.addCases
    (motive:=fun a=>S.A k p≠A' a)
    (fun a=>by simpa only [A',Fin.addCases_left] using S.apart k i ne p a)
    (fun j=>by simpa only [A',Fin.addCases_right,D] using Ne.symm (S.da (Take j) k p)) a
  have apart k l : k≠l→∀ a b,(G k).A a≠(G l).A b := by
    intro ne
    by_cases h : k=i
    · subst k
      rw [ga,go l (Ne.symm ne)]
      exact fun a b=>Ne.symm (sepOther l (Ne.symm ne) b a)
    · by_cases e : l=i
      · subst l;rw [go k h,ga];exact sepOther k h
      · rw [go k h,go l e];exact S.apart k l ne
  have orthOther k (ne : k≠i) p a : dot (S.E k p) (E' a)=0 := Fin.addCases
    (motive:=fun a=>dot (S.E k p) (E' a)=0)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using S.EE k i ne p a)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_right,D] using S.ED k p (Take j)) a
  have ort k l : k≠l→∀ a b,dot ((G k).E a) ((G l).E b)=0 := by
    intro ne
    by_cases h : k=i
    · subst k;rw [ga,go l (Ne.symm ne)]
      exact fun a b=>(dot_comm _ _).trans (orthOther l (Ne.symm ne) b a)
    · by_cases e : l=i
      · subst l;rw [go k h,ga];exact orthOther k h
      · rw [go k h,go l e];exact S.EE k l ne
  have fa k : ∀ a j,F j≠(G k).A a := by
    by_cases h : k=i
    · subst k;rw [ga]
      intro a j
      exact Fin.addCases (motive:=fun a=>F j≠A' a)
        (fun a=>by simpa only [A',Fin.addCases_left] using S.fa i a j)
        (fun k=>by simpa only [A',Fin.addCases_right,D] using Ne.symm (S.df (Take k) j)) a
    · rw [go k h];exact S.fa k
  have ey k : ∀ a j,dot ((G k).E a) (P.y j)=0 := by
    by_cases h : k=i
    · subst k;rw [ga]
      intro a j
      exact Fin.addCases (motive:=fun a=>dot (E' a) (P.y j)=0)
        (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using S.EY i a j)
        (fun k=>by simpa only [E',joinVectors,Fin.addCases_right,D] using w.guardY _ j (Tp k)) a
    · rw [go k h];exact S.EY k
  have ed k : ∀ a j,dot ((G k).E a) (P.v (S.D (Keep j)))=0 := by
    by_cases h : k=i
    · subst k;rw [ga]
      intro a j
      exact Fin.addCases (motive:=fun a=>dot (E' a) (P.v (S.D (Keep j)))=0)
        (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using S.ED i a (Keep j))
        (fun k=>by simpa only [E',joinVectors,Fin.addCases_right,D] using w.guardGuard _ _ (Tp k) (Kz j)) a
    · rw [go k h];exact fun a j=>S.ED k a (Keep j)
  have da k j : ∀ a,S.D (Keep j)≠(G k).A a := by
    by_cases h : k=i
    · subst k;rw [ga];exact fun a=>dsep j a
    · rw [go k h];exact S.da (Keep j) k
  exact ⟨e,(by omega),⟨⟨(fun k=>(G k).a),(fun k=>(G k).e),dims,(fun k=>(G k).apos),
    (fun k=>(G k).A),(fun k=>(G k).E),(fun k=>(G k).L),(fun k t=>(time k t).trans (time 0 t).symm),
    (fun k=>(G k).oL),(fun k=>(G k).ag),(fun k=>(G k).ai),apart,(fun k=>(G k).EI),ort,
    (fun i k=>(G k).EW i),ey,fa,(fun j=>S.D (Keep j)),(fun j=>S.dg _),(fun j=>S.dz _),
    (fun _ _ h=>Ki (S.di h)),independent_injective_owner_subframe _ S.DI Keep (fun _ _ h=>Ki h),
    (fun _ _ ne=>S.DO _ _ (fun h=>ne (Ki h))),(fun i k=>da k i),(fun i j=>S.df _ j),ed⟩⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do throwError m!"unexpected axiom {a}"
      n := n+1
  logInfo m!"audited {n} local declarations"
