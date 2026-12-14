import N1155ChartSymmetry

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open N235 (point_ext sm sm_norm cmul_assoc cmul_one_right cmul_one_left cpow_add cpow_norm)
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def labelAct (k : Nat) (f : Bool) (i j : Nat) : Nat×Nat :=
  (min (SymIx k f i) (SymIx k f j),max (SymIx k f i) (SymIx k f j))

theorem ix_surj (k : Nat) (f : Bool) (j : Nat) (hj : j<1155) :
    ∃ i<1155, SymIx k f i=j := by
  cases f
  · let i := (1155-k%1155+j)%1155
    refine ⟨i,by dsimp [i];omega,?_⟩
    change (k+i)%1155=j
    dsimp [i];omega
  · let i := (k%1155+1155-j)%1155
    refine ⟨i,by dsimp [i];omega,?_⟩
    change (k+1155-i)%1155=j
    dsimp [i];omega

theorem labelAct_label (k : Nat) (f : Bool) {i j : Nat} (h : IsLabel i j) :
    IsLabel (labelAct k f i j).1 (labelAct k f i j).2 := by
  have hi : i<1155 := by unfold IsLabel at h;omega
  have e : SymIx k f i≠SymIx k f j := fun q=>by
    have a := symIx_injective f hi h.2 q
    have b := h.1;omega
  have g := symIx_lt k i f
  have q := symIx_lt k j f
  unfold labelAct IsLabel
  omega

theorem labelAct_surj (k : Nat) (f : Bool) {i j : Nat} (h : IsLabel i j) :
    ∃ a b, IsLabel a b ∧ labelAct k f a b=(i,j) := by
  obtain ⟨p,hp,ep⟩ := ix_surj k f i (by have := h.1;have := h.2;omega)
  obtain ⟨q,hq,eq⟩ := ix_surj k f j h.2
  have ne : p≠q := by intro h';subst q;have := h.1;omega
  by_cases b : p<q
  · exact ⟨p,q,⟨b,hq⟩,by unfold labelAct;rw [ep,eq];apply Prod.ext <;> (have := h.1;omega)⟩
  · exact ⟨q,p,⟨by omega,hp⟩,by unfold labelAct;rw [ep,eq];apply Prod.ext <;> (have := h.1;omega)⟩

theorem chordPower_swap (a : Point R) (i j : Nat) (p : Point R) :
    chordPower a i j p=chordPower a j i p := by
  grind [chordPower,Point.add,Point.sub,Point.normSq]

theorem sorted_chordPower (a : Point R) (i j : Nat) (p : Point R) :
    chordPower a (min i j) (max i j) p=chordPower a i j p := by
  by_cases h : i≤j
  · simp [Nat.min_eq_left h,Nat.max_eq_right h]
  · have h' : j≤i := by omega
    simpa [Nat.min_eq_right h',Nat.max_eq_left h'] using chordPower_swap a j i p

noncomputable def orbitHomeo (a : Point R) (k : Nat) (f : Bool) (u : a.normSq=1)
    (d : (frame a).normSq≠0) : Homeo :=
  chartHomeo a (a.cpow k) f d (by rw [cpow_norm,u,Semiring.one_pow])

theorem orbit_power (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) (i j : Nat) (hi : i<1155) (hj : j<1155)
    (p : Point R) :
    chartPower a (labelAct k f i j).1 (labelAct k f i j).2
       ((orbitHomeo a k f u d).to p) = chartPower a i j p := by
  let z := a.cpow k
  have hu : z.normSq=1 := by dsimp [z];rw [cpow_norm,u,Semiring.one_pow]
  have e1 := symmetry_indexes a u ord k i hi f
  have e2 := symmetry_indexes a u ord k j hj f
  change physical z f (a.cpow i)=a.cpow (SymIx k f i) at e1
  change physical z f (a.cpow j)=a.cpow (SymIx k f j) at e2
  have EP : chartBack a ((orbitHomeo a k f u d).to p) = physical z f (chartBack a p) :=
    back_chart a _ d
  unfold chartPower labelAct
  rw [sorted_chordPower,EP]
  unfold chordPower
  rw [← e1,← e2,← physical_add,← physical_sub]
  rw [physical_norm_delta _ _ _ _ hu,physical_norm _ _ _ hu]

theorem physical_double (z : Point R) (f : Bool) (p : Point R) :
    physical z f (sm 2 p) = sm 2 (physical z f p) := by
  cases f <;> apply point_ext <;> grind [physical,conjIf,PointConj,Point.cmul,sm]

theorem orbit_vertex_iff (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) (p : Point R) :
    OnRegularVertex a ((orbitHomeo a k f u d).to p) ↔ OnRegularVertex a p := by
  let z := a.cpow k
  have hu : z.normSq=1 := by dsimp [z];rw [cpow_norm,u,Semiring.one_pow]
  have EP : chartBack a ((orbitHomeo a k f u d).to p) = physical z f (chartBack a p) :=
    back_chart a _ d
  constructor
  · rintro ⟨j,hj,hp⟩
    obtain ⟨i,hi,e⟩ := ix_surj k f j hj
    have eq := symmetry_indexes a u ord k i hi f
    change physical z f (a.cpow i) = a.cpow (SymIx k f i) at eq
    rw [e] at eq
    rw [EP,← eq,← physical_double] at hp
    exact ⟨i,hi,by
      have h := congrArg (physicalInv z f) hp
      rwa [phys_left_inv z f hu,phys_left_inv z f hu] at h⟩
  · rintro ⟨i,hi,hp⟩
    have eq := symmetry_indexes a u ord k i hi f
    change physical z f (a.cpow i) = a.cpow (SymIx k f i) at eq
    refine ⟨SymIx k f i,symIx_lt k i f,?_⟩
    rw [EP,hp,physical_double,eq]

theorem orbit_away (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) (p : Point R) :
    GraphAway a ((orbitHomeo a k f u d).to p) ↔ GraphAway a p := by
  constructor
  · intro H i j h
    have ij : i<1155 := by unfold IsLabel at h;omega
    have Q := H _ _ (labelAct_label k f h)
    rwa [orbit_power a u ord d k f i j ij h.2 p] at Q
  · intro H i j h
    obtain ⟨r,s,rs,eq⟩ := labelAct_surj k f h
    have ri : r<1155 := by unfold IsLabel at rs;omega
    have Q := orbit_power a u ord d k f r s ri rs.2 p
    rw [eq] at Q
    rw [Q]
    exact H r s rs

theorem orbit_regular (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) (p : Point R) :
    GraphRegular a ((orbitHomeo a k f u d).to p) ↔ GraphRegular a p := by
  let T := orbitHomeo a k f u d
  have E (i j : Nat) (h : IsLabel i j) (x : Point R) :
      chartPower a (labelAct k f i j).1 (labelAct k f i j).2 (T.to x)=chartPower a i j x :=
    orbit_power a u ord d k f i j (by have := h.1;have := h.2;omega) h.2 x
  constructor
  · rintro ⟨vm,i,j,hij,z,F⟩
    obtain ⟨r,s,hrs,eq⟩ := labelAct_surj k f hij
    have er := E r s hrs p
    rw [eq,z] at er
    refine ⟨fun h=>vm ((orbit_vertex_iff a u ord d k f p).mpr h),r,s,hrs,er.symm,?_⟩
    intro m n hmn zero
    have em := E m n hmn p
    rw [zero] at em
    have K := F _ _ (labelAct_label k f hmn) em
    funext y
    have em' := E m n hmn y
    have er' := E r s hrs y
    rw [eq] at er'
    rw [K] at em'
    exact em'.symm.trans er'
  · rintro ⟨vm,i,j,hij,z,F⟩
    have er := E i j hij p
    rw [z] at er
    refine ⟨fun h=>vm ((orbit_vertex_iff a u ord d k f p).mp h),_,_,
      labelAct_label k f hij,er,?_⟩
    intro m n hmn zero
    obtain ⟨r,s,hrs,eq⟩ := labelAct_surj k f hmn
    have es := E r s hrs p
    rw [eq,zero] at es
    have Q := F r s hrs es.symm
    funext y
    have e1 := E r s hrs (T.inv y)
    have e2 := E i j hij (T.inv y)
    rw [eq,T.ti] at e1
    rw [T.ti] at e2
    rw [e1,e2,Q]

noncomputable def arrangementOrbit (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) : ArrangementSymmetry a where
  toHomeo := orbitHomeo a k f u d
  off := orbit_away a u ord d k f
  reg := orbit_regular a u ord d k f
  bounded := isometry_bounded_image _ (chart_isometry a (a.cpow k) f d (by rw [cpow_norm,u,Semiring.one_pow]))

theorem orbitDigon (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (d : (frame a).normSq≠0) (k : Nat) (f : Bool) (C : PlaneSet) (h : GraphDigon a C) :
    GraphDigon a ((arrangementOrbit a u ord d k f).toHomeo.image C) := by
  apply (arrangementOrbit a u ord d k f).digon_image
  · apply isometry_bounded_image
    exact chart_inv_isometry a (a.cpow k) f d (by rw [cpow_norm,u,Semiring.one_pow])
  · exact h

#print axioms orbitDigon
end N1155
