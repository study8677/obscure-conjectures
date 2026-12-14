import AllOrderDigonFaceTransport
import AllOrderDigonPolygonGeometry
import AllOrderDigonOrbitCount

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem turnImage_one (A : PlaneSet) : turnImage Point.one A=A := by
  funext p
  unfold turnImage
  have e : conj (Point.one : Point R)=Point.one := by
    apply point_ext_rc <;> grind [conj,Point.one]
  rw [e,turn_identity]

theorem turn_comm_rc (u v : Point R) : turn u v=turn v u := by
  apply point_ext_rc <;> grind [turn,Point.cmul]

theorem turnImage_comp (u v : Point R) (A : PlaneSet) :
    turnImage u (turnImage v A)=turnImage (turn u v) A := by
  funext p
  unfold turnImage
  rw [turn_assoc]
  have E : turn (conj v) (conj u)=conj (turn u v) := by
    apply point_ext_rc <;> grind [turn,conj,Point.cmul]
  rw [E]

theorem turnImage_component (S : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (hS : ∀ p,S (turn u p)↔S p) (p : Point R) :
    turnImage u (ConnectedComponent S p)=ConnectedComponent S (turn u p) := by
  funext q
  apply propext
  have E := turn_component_iff S u hu hS p (turn (conj u) q)
  rw [turn_surj u q hu] at E
  exact E.symm

def Polygon.digonFace {n} (P : Polygon n) (A : PlaneSet) : Prop :=
  ∃ p,away P.carriers p ∧ A=ConnectedComponent (away P.carriers) p ∧
    twoBoundaryEdges (regularBoundary P.carriers P.marks p)

theorem Polygon.turn_digon {n} (P : Polygon n) (k : Fin n) (A : PlaneSet)
    (h : P.digonFace A) : P.digonFace (turnImage (P.vert k) A) := by
  obtain ⟨p,pa,rfl,edges⟩ := h
  refine ⟨turn (P.vert k) p,((P.rotation k).away_iff p).mpr pa,?_,?_⟩
  · exact turnImage_component _ _ (P.vert_unit k) (P.rotation k).away_iff p
  · exact (P.rotation k).digon_forward p edges

def Polygon.orbitRel {n} (P : Polygon n) (A B : PlaneSet) : Prop :=
  ∃ k : Fin n, turnImage (P.vert k) A=B

theorem Polygon.orbitRel_symm {n} (P : Polygon n) (hn : 0<n) (A B : PlaneSet) :
    P.orbitRel A B→P.orbitRel B A := by
  rintro ⟨k,rfl⟩
  let o : Fin n := ⟨0,hn⟩
  obtain ⟨j,j0⟩ := shift_surjective k o
  have E : turn (P.vert j) (P.vert k)=Point.one := by
    rw [turn_comm_rc,← P.shift_vert,j0]
    rfl
  exact ⟨j,by rw [turnImage_comp,E,turnImage_one]⟩

theorem Polygon.orbitRel_trans {n} (P : Polygon n) (A B C : PlaneSet) :
    P.orbitRel A B→P.orbitRel B C→P.orbitRel A C := by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨shifted j i,by rw [P.shift_vert,turnImage_comp]⟩

theorem nodup_map_if_injective {α β : Type} (f : α→β) (inj : Function.Injective f) (L : List α)
    (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a T ih =>
    have h' := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    exact ⟨fun p=>by obtain ⟨b,m,e⟩ := List.mem_map.mp p; exact h'.1 ((inj e) ▸ m),ih h'.2⟩

theorem Polygon.orbit_class {n} (P : Polygon n) (hn : 3≤n) (A : PlaneSet)
    (h : P.digonFace A) :
    ∃ C : List PlaneSet, C.Nodup ∧ C.length=n ∧ ∀ B,B∈C ↔ P.orbitRel A B := by
  obtain ⟨p,pa,rfl,edges⟩ := h
  let F := fun k : Fin n=>turnImage (P.vert k) (ConnectedComponent (away P.carriers) p)
  have F_eq (k : Fin n) : F k=ConnectedComponent (away P.carriers) (turn (P.vert k) p) :=
    turnImage_component _ _ (P.vert_unit k) (P.rotation k).away_iff p
  have inj : Function.Injective F := by
    intro i j eq
    rw [F_eq,F_eq] at eq
    exact P.digon_orbit_injective hn p pa edges eq
  let C := (List.finRange n).map F
  refine ⟨C,nodup_map_if_injective _ inj _ (List.nodup_finRange _),by simp [C],?_⟩
  intro B
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    exact List.mem_map.mpr ⟨i,by simp,e⟩

theorem Polygon.digon_count_divisible {n} (P : Polygon n) (hn : 3≤n) (L : List PlaneSet)
    (distinct : L.Nodup) (complete : ∀ A,A∈L↔P.digonFace A) : n∣L.length := by
  apply length_divisible_of_equal_classes P.orbitRel
    (P.orbitRel_symm (by omega)) P.orbitRel_trans n (by omega) L distinct
  · rintro A ha _ ⟨k,rfl⟩
    exact (complete _).mpr (P.turn_digon k A ((complete A).mp ha))
  · intro A h
    exact P.orbit_class hn A ((complete A).mp h)

#print axioms Polygon.digon_count_divisible
end A359AllOrder
