import TreeUpper
import Counterexample

namespace WienerDiameter

def Reach (A : Adj) (x y : V) : Prop := ∃ k,Walk A k x y
def Connected (A : Adj) : Prop := ∀ x y,Reach A x y

def deletedEdge (A : Adj) (c d : V) (x y : V) : Bool :=
  if (x=c∧y=d)∨(x=d∧y=c) then false else A x y

/-- Standard undirected forest characterization: deleting an edge
leaves no path between its endpoints. -/
def Acyclic (A : Adj) : Prop :=
  ∀ c d,A c d=true → ¬Reach (deletedEdge A c d) c d

theorem tree_from_acyclic (A : Adj) (conn : Connected A) (ac : Acyclic A) : Tree A := by
  classical
  refine ⟨conn,?_⟩
  intro c d cd
  let R := Reach (deletedEdge A c d) c
  let side : V→Bool := fun x=>if R x then false else true
  have rr : R c := ⟨0,Walk.nil _⟩
  have dn : ¬R d := ac c d cd
  have lr : side c=false := by unfold side; rw [ite_eq_left rr]
  have rs : side d=true := by unfold side; rw [ite_eq_right dn]
  refine ⟨side,⟨lr,rs,?_⟩⟩
  intro x y xy sx sy
  have X : R x := by
    by_cases reached : R x
    · exact reached
    · unfold side at sx
      rw [ite_eq_right reached] at sx
      contradiction
  have Y : ¬R y := by
    intro r
    unfold side at sy
    rw [ite_eq_left r] at sy
    contradiction
  by_cases K : (x=c∧y=d)∨(x=d∧y=c)
  · rcases K with direct | back
    · exact direct
    · exact False.elim (dn (back.1 ▸ X))
  · have rem : deletedEdge A c d x y=true := by unfold deletedEdge;rw [ite_eq_right K];exact xy
    obtain ⟨p,path⟩ := X
    exact False.elim (Y ⟨p+1,walk_append _ _ _ _ _ _ path (walk_edge _ rem)⟩)

theorem acyclic_from_tree (A : Adj) (S : Simple A) (T : Tree A) : Acyclic A := by
  intro c d cd reachable
  obtain ⟨side,C⟩ := T.2 c d cd
  have edgeStay (x y : V) (H : deletedEdge A c d x y=true) : side x=side y := by
    have empty : ¬((x=c∧y=d)∨(x=d∧y=c)) := by
      intro K
      unfold deletedEdge at H
      rw [ite_eq_left K] at H
      contradiction
    have adj : A x y=true := by unfold deletedEdge at H; rwa [ite_eq_right empty] at H
    cases sx : side x <;> cases sy : side y
    · rfl
    · exact False.elim (empty (Or.inl (C.unique x y adj sx sy)))
    · have E : A y x=true := (S.symm y x).trans adj
      obtain ⟨q,p⟩ := C.unique y x E sy sx
      exact False.elim (empty (Or.inr ⟨p,q⟩))
    · rfl
  obtain ⟨k,path⟩ := reachable
  have sameLayer (x y : V) (p : Nat) (w : Walk (deletedEdge A c d) p x y) :
      side x=side y := by
    induction w with
    | nil => rfl
    | cons edge rest ih => exact (edgeStay _ _ edge).trans ih
  have invalid := sameLayer c d k path
  rw [C.c_side,C.d_side] at invalid
  contradiction

theorem tree_characterization (A : Adj) (S : Simple A) :
    Tree A ↔ Connected A ∧ Acyclic A :=
  ⟨fun T=>⟨T.1,acyclic_from_tree A S T⟩,fun H=>tree_from_acyclic A H.1 H.2⟩

def Wiener (D : Metric) : Int :=
  dsum (fun x y=>if x.val<y.val then (D x y:Int) else 0)

theorem twice_eq (A : Adj) (D : Metric) (S : Simple A) (E : Exact A D) :
    twiceWiener D=2*Wiener D := by
  let F : V→V→Int := fun x y=>if x.val<y.val then (D x y:Int) else 0
  have term (x y : V) : (D x y:Int)=F x y+F y x := by
    unfold F
    by_cases L : x.val<y.val
    · rw [ite_eq_left L,ite_eq_right (by omega)]
      simp
    · by_cases R : y.val<x.val
      · rw [ite_eq_right L,ite_eq_left R,Int.zero_add]
        exact congrArg (fun a : Nat=>(a:Int)) (distance_symm A D S E x y)
      · have xy : x=y := Fin.ext (by omega)
        rw [ite_eq_right L,ite_eq_right R]
        change (D x y:Int)=0
        rw [(distance_zero A D E x y).mpr xy]
        rfl
  have G : dsum (fun x y=>F y x)=dsum F := by
    unfold dsum
    exact sumV_swap _
  change dsum (fun x y=>(D x y:Int))=2*dsum F
  rw [show (fun x y=>(D x y:Int))=(fun x y=>F x y+F y x) from funext (fun x=>funext (term x)),dsum_add,G]
  omega

theorem original_tree_upper (A : Adj) (D : Metric) (S : Simple A) (E : Exact A D)
    (T : Acyclic A) (d : DiameterFive D) : Wiener D≤388 := by
  have conn : Connected A := fun x y=>⟨D x y,E.attains x y⟩
  have bound := tree_upper A D S E (tree_from_acyclic A conn T) d
  rw [twice_eq A D S E] at bound
  omega

theorem explicit_counterexample :
    ∃ A D,Simple A ∧ Exact A D ∧ DiameterFive D ∧ Wiener D=390 ∧
      ∀ B E,Simple B → Exact B E → Acyclic B → DiameterFive E → Wiener E < Wiener D := by
  let A := Counterexample.graph
  let D := Counterexample.distances
  have h := Counterexample.graph_simple
  have e := Counterexample.graph_exact
  have w : Wiener D=390 := by
    have result : twiceWiener D=780 := Counterexample.sum_exact
    rw [twice_eq A D h e] at result
    omega
  refine ⟨A,D,h,e,Counterexample.diameter,w,?_⟩
  intro B E hB hE t d
  have H := original_tree_upper B E hB hE t d
  omega

end WienerDiameter
