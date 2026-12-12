import ActiveLabelB

namespace LiteralVincular

/-- Explicit occurrence definitions: four letters in order, with the only
required adjacency being between a and b. -/
def containsLeft (w : List Nat) : Prop :=
  ∃ l p r t : List Nat, ∃ x a b y : Nat,
    w=l++x::(p++a::b::(r++y::t)) ∧ a<x ∧ x<y ∧ y<b

def containsRight (w : List Nat) : Prop :=
  ∃ l p r t : List Nat, ∃ a b x y : Nat,
    w=l++a::b::(p++x::(r++y::t)) ∧ a<x ∧ x<y ∧ y<b

theorem safe_edges (pat : Pattern) (l w : List Nat) :
    safe pat l w ↔ ∀ u r a b, w=u++a::b::r → ¬bad pat a b (u.reverse++l) r := by
  induction w generalizing l with
  | nil =>
    constructor
    · intro _ u r a b e
      cases u <;> simp at e
    · intro _
      trivial
  | cons x w ih =>
    cases w with
    | nil =>
      constructor
      · intro _ u r a b e
        have len := congrArg List.length e
        simp only [List.length_cons,List.length_nil,List.length_append] at len
        omega
      · intro _
        trivial
    | cons y w =>
      rw [safe_cons_cons,ih]
      constructor
      · rintro ⟨head,tail⟩ u r a b e
        cases u with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at e
          rcases e with ⟨rfl,rfl,rfl⟩
          exact head
        | cons c u =>
          simp only [List.cons_append,List.cons.injEq] at e
          rcases e with ⟨rfl,et⟩
          have t := tail u r a b et
          simpa using t
      · intro H
        refine ⟨H [] w x y rfl,?_⟩
        intro u r a b e
        have t := H (x::u) r a b (congrArg (x::·) e)
        simpa using t

theorem increasingInside_exact (a b : Nat) (w : List Nat) :
    increasingInside a b w ↔ ∃ p r t : List Nat, ∃ x y : Nat,
      w=p++x::(r++y::t) ∧ a<x ∧ x<y ∧ y<b := by
  induction w with
  | nil =>
    constructor
    · intro h; exact False.elim h
    · rintro ⟨p,r,t,x,y,e,_,_,_⟩
      cases p <;> simp at e
  | cons z w ih =>
    constructor
    · rintro (⟨y,hy,az,zy,yb⟩|h)
      · obtain ⟨r,t,e⟩ := split_at_mem y w hy
        exact ⟨[],r,t,z,y,congrArg (z::·) e,az,zy,yb⟩
      · obtain ⟨p,r,t,x,y,e,ax,xy,yb⟩ := ih.mp h
        exact ⟨z::p,r,t,x,y,congrArg (z::·) e,ax,xy,yb⟩
    · rintro ⟨p,r,t,x,y,e,ax,xy,yb⟩
      cases p with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        exact Or.inl ⟨y,List.mem_append.mpr (Or.inr List.mem_cons_self),ax,xy,yb⟩
      | cons c p =>
        simp only [List.cons_append,List.cons.injEq] at e
        exact Or.inr (ih.mpr ⟨p,r,t,x,y,e.2,ax,xy,yb⟩)

theorem avoidsLeft_exact (w : List Nat) : avoids .left w ↔ ¬containsLeft w := by
  rw [avoids,safe_edges]
  constructor
  · intro h
    rintro ⟨l,p,r,t,x,a,b,y,e,ax,xy,yb⟩
    have ew : w=(l++x::p)++a::b::(r++y::t) := by simpa [List.append_assoc] using e
    have hx : x∈(l++x::p).reverse++[] := by simp
    have hy : y∈r++y::t := List.mem_append.mpr (Or.inr List.mem_cons_self)
    exact h _ _ _ _ ew ⟨x,hx,y,hy,ax,xy,yb⟩
  · intro h u r a b e
    rintro ⟨x,hx,y,hy,ax,xy,yb⟩
    have hm : x∈u := by simpa using hx
    obtain ⟨l,p,he⟩ := split_at_mem x u hm
    obtain ⟨s,t,hr⟩ := split_at_mem y r hy
    apply h
    refine ⟨l,p,s,t,x,a,b,y,?_,ax,xy,yb⟩
    rw [e,he,hr]
    simp [List.append_assoc]

theorem avoidsRight_exact (w : List Nat) : avoids .right w ↔ ¬containsRight w := by
  rw [avoids,safe_edges]
  constructor
  · intro h
    rintro ⟨l,p,r,t,a,b,x,y,e,ax,xy,yb⟩
    exact h _ _ _ _ e (increasingInside_exact a b _ |>.mpr ⟨p,r,t,x,y,rfl,ax,xy,yb⟩)
  · intro h u r a b e hbad
    obtain ⟨p,s,t,x,y,hr,ax,xy,yb⟩ := (increasingInside_exact a b r).mp hbad
    exact h ⟨u,p,s,t,a,b,x,y,hr ▸ e,ax,xy,yb⟩

/-- The unresolved crossing equality, on exact literal avoiders.
    Rank labels are 0 through n−1, which are order-isomorphic to [n]. -/
theorem original_crossing_wilf (n : Nat) :
    ∃ L R : List (List Nat), L.Nodup ∧ R.Nodup ∧ L.length=R.length ∧
      (∀ w, w∈L ↔ w.Perm (List.range n) ∧ ¬containsLeft w) ∧
      (∀ w, w∈R ↔ w.Perm (List.range n) ∧ ¬containsRight w) := by
  refine ⟨literalPool .left n,literalPool .right n,literalPool_nodup _ _,literalPool_nodup _ _,
    vincular_literal_wilf n,?_,?_⟩
  · intro w
    rw [literalPool_exact,avoidsLeft_exact]
  · intro w
    rw [literalPool_exact,avoidsRight_exact]

end LiteralVincular
