import AWGNFullGuardSideSample
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure FullGuardDuoState {m n f b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (W0 : Fin n→Fin (n+6)→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+6)→R) where
  τ : Nat→Nat
  ss : StrictSteps τ
  ar : Fin 2→Nat
  apos : ∀ i,0<ar i
  nr : Fin 2→Nat
  A : (i : Fin 2)→Fin (ar i)→CentroidBlock m
  E : (i : Fin 2)→Fin (nr i)→Fin (n+6)→R
  P : ∀ i,FullGuardSideSample fr W0 ω v τ (A i) (E i)
  hist : ∀ i,ExteriorProbeHistory fr W0 ω v τ (A i) (E i)
  ag : ∀ i j,good (A i j)
  ai : ∀ i,Function.Injective (A i)
  aa : ∀ i j,i≠j→∀ u w,A i u≠A j w
  fa : ∀ j i a,F j≠A i a
  EI : ∀ i,CoordinateIndependent (E i)
  EW : ∀ i a j,dot (W0 a) (E i j)=0
  EE : ∀ i j,i≠j→∀ a b,dot (E i a) (E j b)=0
  EY : ∀ i a j,dot (E i a) (y j)=0
  D : Fin b→CentroidBlock m
  dg : ∀ i,good (D i)
  dz : ∀ i,ω (D i)=0
  di : Function.Injective D
  da : ∀ k i a,D k≠A i a
  df : ∀ k j,D k≠F j
  DD : CoordinateIndependent (fun k=>v (D k))
  off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0
  DV : ∀ k,∃ j,v (D k) j≠0
  ED : ∀ i a k,dot (E i a) (v (D k))=0
  dim : nr 0+nr 1+b=6

set_option maxHeartbeats 33000000 in
theorem FullGuardDuoState.routes {m n f b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+6)→R}
    (P : FullGuardDuoState (b:=b) fr W0 ω v F y)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (2+b) good Z F (f+2)) ∨
    ∃ (i : Fin 2) (u : Fin b→R),(P.P i).Ω=0 ∧ (∀ k,0≤u k) ∧ (∃ k,0<u k) ∧
      (P.P i).x=(fun j=> -(coordinates (fun k=>v (P.D k)) u j)) ∧
      (∀ k,0<u k→∀ j,j≠i→dot (v (P.D k)) (P.P j).x=0) ∧
      (∀ k,0<u k→∀ j,dot (v (P.D k)) (y j)=0) ∧
      (∀ k j,0<u k→u j=0→dot (v (P.D k)) (v (P.D j))=0) := by
  let L := fun (U : Nat→R) (a : R) (h : RealConverges U a)=>limit_along_strict_steps U a h P.τ P.ss
  let G0 := joinVectors (P.E 0) (P.E 1)
  let H0 := joinVectors W0 G0
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have GO {x : Fin (n+6)→R} (x0 : ∀ j,dot (P.E 0 j) x=0) (x1 : ∀ j,dot (P.E 1 j) x=0) j :
      dot (G0 j) x=0 := Fin.addCases (motive:=fun j=>dot (G0 j) x=0)
    (fun j=>by simpa only [G0,joinVectors,Fin.addCases_left] using x0 j)
    (fun j=>by simpa only [G0,joinVectors,Fin.addCases_right] using x1 j) j
  have HO {x : Fin (n+6)→R} (xW : ∀ j,dot (W0 j) x=0)
      (x0 : ∀ j,dot (P.E 0 j) x=0) (x1 : ∀ j,dot (P.E 1 j) x=0) j :
      dot (H0 j) x=0 := Fin.addCases (motive:=fun j=>dot (H0 j) x=0)
    (fun j=>by simpa only [H0,joinVectors,Fin.addCases_left] using xW j)
    (fun j=>by simpa only [H0,joinVectors,Fin.addCases_right] using GO x0 x1 j) j
  have G0i := AwgnFieldProjection.independent_orthogonal_join _ _ (P.EI 0) (P.EI 1) (P.EE _ _ (by decide))
  have Hi : CoordinateIndependent H0 := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 G0i
    (fun i j=>(dot_comm _ _).trans (GO (fun k=>(dot_comm _ _).trans (P.EW 0 i k))
      (fun k=>(dot_comm _ _).trans (P.EW 1 i k)) j))
  have cross i j (ne : i≠j) a : dot (P.E i a) (P.P j).x=0 :=
    P.hist i id (fun t=>Nat.lt_succ_self t) (P.aa i j ne) (P.P j).trace a
  have xx i j a : dot (P.E i a) (P.P j).x=0 := by
    by_cases e:i=j
    · subst j;exact (P.P i).trace.orthE a
    · exact cross i j e a
  have HX k i : dot (H0 k) (P.P i).x=0 := HO (P.P i).trace.orthW (xx 0 i) (xx 1 i) k
  have HD k j : dot (H0 k) (v (P.D j))=0 :=
    HO (geo.2.1 _ (P.dg j) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ (P.dg j))) (fun u=>P.ED 0 u j) (fun u=>P.ED 1 u j) k
  have HY k j : dot (H0 k) (y j)=0 := HO (geo.2.2 _ (fg j) _ (yl j)) (fun u=>P.EY 0 u j) (fun u=>P.EY 1 u j) k
  have nz i (h : (P.P i).Ω=0) : ∃ j,(P.P i).x j≠0 := by
    apply Classical.byContradiction
    intro no
    have e : (P.P i).x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have m := (P.P i).trace.mass
    rw [h,e] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  let F0 : Fin (b+f)→CentroidBlock m := Fin.addCases P.D F
  have fg0 i : good (F0 i) := Fin.addCases (motive:=fun i=>good (F0 i))
    (fun i=>by simpa only [F0,Fin.addCases_left] using P.dg i)
    (fun i=>by simpa only [F0,Fin.addCases_right] using fg i) i
  have fi0 : Function.Injective F0 := fin_join_injective_disjoint _ _ P.di fi P.df
  have cap t i j (ne : i≠j) : dot (Z (P.τ t) (F0 i)) (Z (P.τ t) (F0 j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg0 i) (fg0 j) (fun e=>ne (fi0 e))
  have dim : (n+(P.nr 0+P.nr 1))+b=n+6 := by have h:=P.dim;omega
  rcases prepared_duo_full_guard_normal P.ar (fun t=>W (P.τ t)) (fun t=>Z (P.τ t)) o good
    (fun t=>s (P.τ t)) K S (fun t=>sp (P.τ t)) P.A P.ag P.aa
    (fun t i=>(P.P i).α t) (fun t i=>(P.P i).ap t) (fun t i=>(P.P i).am t) (fun i=>(P.P i).trace.block)
    P.D F P.dg fg P.da P.fa cap H0 Hi dim (fun i=>v (P.D i)) P.DD P.off P.DV
    (fun i j=>L _ _ (iv _ (P.dg i) j)) (fun i=>L _ _ (P.dz i ▸ iw _ (P.dg i)))
    (fun i=>(P.P i).x) (fun i=>(P.P i).Ω) y nz HX HD HY (fun i j=>L _ _ (yl i j))
    (fun i=>(P.P i).trace.limW) (fun i=>(P.P i).trace.limV) with win|active
  · let ar := fun i=>P.ar i-1
    have sz i : ar i+1=P.ar i := by have q:=P.apos i;dsimp [ar];omega
    let j := fun i (k : Fin (ar i+1))=>Fin.cast (sz i) k
    let A := fun i k=>P.A i (j i k)
    let α := fun t i k=>(P.P i).α t (j i k)
    have uncast t : (fun i=>coordinates (fun k=>Z (P.τ t) (A i k)) (α t i))=
        (fun i=>coordinates (fun k=>Z (P.τ t) (P.A i k)) ((P.P i).α t)) := by
      funext i p
      exact cast_fin_sum (sz i) (fun k=>(P.P i).α t k*Z (P.τ t) (P.A i k) p)
    have eq t : (fun i=>Z (P.τ t) (F0 i))=
        Fin.addCases (motive:=fun _=>Fin (n+6)→R) (fun k=>Z (P.τ t) (P.D k)) (fun j=>Z (P.τ t) (F j)) := by
      funext i
      exact Fin.addCases (motive:=fun i=>Z (P.τ t) (F0 i)=Fin.addCases
        (motive:=fun _=>Fin (n+6)→R) (fun k=>Z (P.τ t) (P.D k)) (fun j=>Z (P.τ t) (F j)) i)
        (fun _=>by simp only [F0,Fin.addCases_left]) (fun _=>by simp only [F0,Fin.addCases_right]) i
    change HasTargetDotEdges (f+2) (fun t=>Fin.addCases
      (fun i=>coordinates (fun j=>Z (P.τ t) (P.A i j)) ((P.P i).α t)) (fun i=>Z (P.τ t) (F0 i))) at win
    exact Or.inl (append_guard_family_sized_witness ar good Z F A P.D (fun i k=>P.ag i (j i k)) P.dg
      (fun k i a=>P.da k i (j i a)) P.di (fun i l ne a b=>P.aa i l ne (j i a) (j l b))
      (fun i a k=>Ne.symm (P.fa k i (j i a))) P.df P.τ P.ss α
      (fun t i k=>(P.P i).ap t (j i k)) (fun t i=>(cast_fin_sum (sz i) ((P.P i).α t)).trans ((P.P i).am t))
      (by simpa only [uncast,←eq] using win))
  · exact Or.inr active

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
