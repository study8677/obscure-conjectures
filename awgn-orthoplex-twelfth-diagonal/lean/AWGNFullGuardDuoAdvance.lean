import AWGNFullGuardDuoStateSwap
import AWGNTwelfthFullGuardDuoEntry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem FullGuardDuoState.advanceLeft {m n f b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+6)→R}
    (P : FullGuardDuoState (b:=b) fr W0 ω v F y)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (u : Fin b→R) (uz : (P.P 0).Ω=0) (u0 : ∀ k,0≤u k) (up : ∃ k,0<u k)
    (anti : (P.P 0).x=(fun j=> -(coordinates (fun k=>v (P.D k)) u j)))
    (uy : ∀ k,0<u k→∀ j,dot (v (P.D k)) (y j)=0)
    (uc : ∀ k j,0<u k→u j=0→dot (v (P.D k)) (v (P.D j))=0) :
    ∃ e : Nat,e<b ∧ Nonempty (FullGuardDuoState (b:=e) fr W0 ω v F y) := by
  obtain ⟨g,e,ge,gp,d,l,di,li,dp,lz,sep,eq⟩ := finite_guard_support_partition (fun k=>v (P.D k)) u u0 up
  let D := fun k=>P.D (d k)
  let T := fun k=>P.D (l k)
  let γ := fun k=>u (d k)
  let A₀ := Fin.addCases (motive:=fun _=>CentroidBlock m) (P.A 0) D
  let E₀ := joinVectors (P.E 0) (fun k=>v (D k))
  have dg k : good (D k) := P.dg (d k)
  have da k a : D k≠P.A 0 a := P.da (d k) 0 a
  have di' : Function.Injective D := fun _ _ h=>di (P.di h)
  have dI : CoordinateIndependent (fun k=>v (D k)) := independent_injective_owner_subframe _ P.DD d (fun _ _ h=>di h)
  have opp : (P.P 0).x=(fun j=> -(coordinates (fun k=>v (D k)) γ j)) := by simpa only [eq] using anti
  obtain ⟨η,es,L',sch,ext⟩ := (P.P 0).advance id (fun t=>Nat.lt_succ_self t) D dg
    (fun k=>P.dz (d k)) da di' dI (fun i k=>P.ED 0 i (d k)) γ dp uz opp
  have mg (j : Fin (P.ar 0+g)) : good (A₀ j) := Fin.addCases (motive:=fun j=>good (A₀ j))
    (fun j=>by simpa only [A₀,Fin.addCases_left] using P.ag 0 j)
    (fun k=>by simpa only [A₀,Fin.addCases_right] using dg k) j
  have mi : Function.Injective A₀ := fin_join_injective_disjoint _ _ (P.ai 0) di' (fun a k=>Ne.symm (da k a))
  have leftI : CoordinateIndependent E₀ :=
    AwgnFieldProjection.independent_orthogonal_join _ _ (P.EI 0) dI (fun i k=>P.ED 0 i (d k))
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have leftW i j : dot (W0 i) (E₀ j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E₀ j)=0)
    (fun j=>by simpa only [E₀,joinVectors,Fin.addCases_left] using P.EW 0 i j)
    (fun k=>by simpa only [E₀,joinVectors,Fin.addCases_right] using
      (geo.2.1 _ (dg k) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (iv _ (dg k)) i)) j
  obtain ⟨ξ,xs,⟨Lq⟩⟩ := L'.compactOn_some WL mg mi sp ω v iw iv
  let τ' := fun t=>L'.σ (ξ t)
  have ts' : StrictSteps τ' := strict_steps_compose_sequences L'.σ ξ L'.ss xs
  let δ := fun t=>η (ξ t)
  have ds : StrictSteps δ := strict_steps_compose_sequences η ξ es xs
  have time : (fun t=>P.τ (δ t))=τ' := funext (fun t=>(sch (ξ t)).symm)
  let LS : FullGuardSideSample fr W0 ω v τ' A₀ E₀ :=
    Lq.fullGuardSideSample xs ext WL K0 sp mg mi leftI leftW iw iv
  let RS : FullGuardSideSample fr W0 ω v τ' (P.A 1) (P.E 1) := time ▸ (P.P 1).along δ ds
  have LH : ExteriorProbeHistory fr W0 ω v τ' A₀ E₀ := ExteriorProbeHistory.along ext ξ xs
  have RH : ExteriorProbeHistory fr W0 ω v τ' (P.A 1) (P.E 1) := by
    rw [←time]
    exact ExteriorProbeHistory.along (P.hist 1) δ ds
  let ar : Fin 2→Nat := Fin.cases (P.ar 0+g) (fun _ : Fin 1=>P.ar 1)
  let nr : Fin 2→Nat := Fin.cases (P.nr 0+g) (fun _ : Fin 1=>P.nr 1)
  let A : (i : Fin 2)→Fin (ar i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i)→CentroidBlock m) A₀ (fun _=>P.A 1)
  let E : (i : Fin 2)→Fin (nr i)→Fin (n+6)→R :=
    Fin.cases (motive:=fun i=>Fin (nr i)→Fin (n+6)→R) E₀ (fun _=>P.E 1)
  have ab u k : A₀ u≠P.A 1 k := Fin.addCases (motive:=fun u=>A₀ u≠P.A 1 k)
    (fun a=>by simpa only [A₀,Fin.addCases_left] using P.aa 0 1 (by decide) a k)
    (fun a=>by simpa only [A₀,Fin.addCases_right] using P.da (d a) 1 k) u
  have eab u k : dot (E₀ u) (P.E 1 k)=0 :=
    Fin.addCases (motive:=fun u=>dot (E₀ u) (P.E 1 k)=0)
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_left] using P.EE 0 1 (by decide) a k)
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_right,dot_comm] using P.ED 1 k (d a)) u
  have e0y u k : dot (E₀ u) (y k)=0 :=
    Fin.addCases (motive:=fun u=>dot (E₀ u) (y k)=0)
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_left] using P.EY 0 a k)
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_right] using uy (d a) (dp a) k) u
  have e0D u k : dot (E₀ u) (v (T k))=0 :=
    Fin.addCases (motive:=fun u=>dot (E₀ u) (v (T k))=0)
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_left,T] using P.ED 0 a (l k))
      (fun a=>by simpa only [E₀,joinVectors,Fin.addCases_right,D,T] using uc _ _ (dp a) (lz k)) u
  have f0 k u : F k≠A₀ u := Fin.addCases (motive:=fun u=>F k≠A₀ u)
    (fun a=>by simpa only [A₀,Fin.addCases_left] using P.fa k 0 a)
    (fun a=>by simpa only [A₀,Fin.addCases_right] using Ne.symm (P.df (d a) k)) u
  have d0 k u : T k≠A₀ u := Fin.addCases (motive:=fun u=>T k≠A₀ u)
    (fun a=>by simpa only [T,A₀,Fin.addCases_left] using P.da (l k) 0 a)
    (fun a=>by
      simp only [T,A₀,Fin.addCases_right,D]
      exact fun h=>sep a k (P.di h.symm)) u
  have dti : Function.Injective T := fun _ _ h=>li (P.di h)
  have two (i : Fin 2) : i=0 ∨ i=1 := by decide +revert
  refine ⟨e,by omega,⟨{
    τ := τ'
    ss := ts'
    ar := ar
    apos := Fin.cases (motive:=fun i=>0<ar i) (by have p:=P.apos 0;change 0<P.ar 0+g;omega) (fun _=>P.apos 1)
    nr := nr
    A := A
    E := E
    P := Fin.cases (motive:=fun i=>FullGuardSideSample fr W0 ω v τ' (A i) (E i)) LS (fun _=>RS)
    hist := fun i=>Fin.cases (motive:=fun i=>ExteriorProbeHistory fr W0 ω v τ' (A i) (E i)) LH (fun _=>RH) i
    ag := Fin.cases (motive:=fun i=>∀ j,good (A i j)) mg (fun _=>P.ag 1)
    ai := Fin.cases (motive:=fun i=>Function.Injective (A i)) mi (fun _=>P.ai 1)
    aa := ?_
    fa := fun j=>Fin.cases (motive:=fun i=>∀ a,F j≠A i a) (f0 j) (fun _=>P.fa j 1)
    EI := Fin.cases (motive:=fun i=>CoordinateIndependent (E i)) leftI (fun _=>P.EI 1)
    EW := Fin.cases (motive:=fun i=>∀ a j,dot (W0 a) (E i j)=0) leftW (fun _=>P.EW 1)
    EE := ?_
    EY := Fin.cases (motive:=fun i=>∀ a j,dot (E i a) (y j)=0) e0y (fun _=>P.EY 1)
    D := T
    dg := fun k=>P.dg (l k)
    dz := fun k=>P.dz (l k)
    di := dti
    da := fun k=>Fin.cases (motive:=fun i=>∀ a,T k≠A i a) (d0 k) (fun _=>P.da (l k) 1)
    df := fun k j=>P.df (l k) j
    DD := independent_injective_owner_subframe _ P.DD l (fun _ _ h=>li h)
    off := fun i j ne=>P.off (l i) (l j) (fun e=>ne (li e))
    DV := fun k=>P.DV (l k)
    ED := Fin.cases (motive:=fun i=>∀ a k,dot (E i a) (v (T k))=0) e0D (fun _ a k=>P.ED 1 a (l k))
    dim := ?_ }⟩⟩
  · intro i j ne u w
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
    · exact (ne rfl).elim
    · exact ab u w
    · exact Ne.symm (ab w u)
    · exact (ne rfl).elim
  · intro i j ne u w
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
    · exact (ne rfl).elim
    · exact eab u w
    · exact (dot_comm _ _).trans (eab w u)
    · exact (ne rfl).elim
  · have h := P.dim
    change (P.nr 0+g)+P.nr 1+e=6
    omega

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
