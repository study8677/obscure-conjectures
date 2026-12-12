import Lean

namespace LiteralVincular

inductive Pattern where
  | left
  | right

def increasingInside (a b : Nat) : List Nat → Prop
  | [] => False
  | x::t => (∃ y∈t, a<x ∧ x<y ∧ y<b) ∨ increasingInside a b t

def bad (pat : Pattern) (a b : Nat) (l r : List Nat) : Prop :=
  match pat with
  | .left => ∃ x∈l, ∃ y∈r, a<x ∧ x<y ∧ y<b
  | .right => increasingInside a b r

def safe (pat : Pattern) (l : List Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a::b::t => ¬bad pat a b l t ∧ safe pat (a::l) (b::t)

def avoids (pat : Pattern) (w : List Nat) : Prop := safe pat [] w

def insertGate (pat : Pattern) (l : List Nat) (m : Nat) (r : List Nat) : List Nat → Prop
  | [] => True
  | [a] => ¬bad pat a m l r
  | a::b::t => insertGate pat (a::l) m r (b::t)

theorem increasingInside_insert_high (a b m : Nat) (h : b≤m) (u v : List Nat) :
    increasingInside a b (u++m::v) ↔ increasingInside a b (u++v) := by
  induction u with
  | nil =>
    simp only [List.nil_append,increasingInside,or_iff_right_iff_imp]
    intro e
    obtain ⟨y,_,_,_,_⟩ := e
    omega
  | cons x u ih =>
    simp only [List.cons_append,increasingInside,ih]
    have e : (∃ y∈u++m::v, a<x ∧ x<y ∧ y<b) ↔
        (∃ y∈u++v, a<x ∧ x<y ∧ y<b) := by
      simp only [List.mem_append,List.mem_cons]
      constructor
      · rintro ⟨y,hy,hy'⟩
        rcases hy with hy | h0 | h1
        · exact ⟨y,Or.inl hy,hy'⟩
        · have q:=hy'.2.2
          omega
        · exact ⟨y,Or.inr h1,hy'⟩
      · rintro ⟨y,hy,hy'⟩
        exact ⟨y,hy.elim Or.inl (fun h=>Or.inr (Or.inr h)),hy'⟩
    rw [e]

theorem bad_insert_left_high (pat : Pattern) (a b m : Nat) (h : b≤m) (u v r : List Nat) :
    bad pat a b (u++m::v) r ↔ bad pat a b (u++v) r := by
  cases pat with
  | right => rfl
  | left =>
    simp only [bad,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨x,hx,y,hy,z⟩
      rcases hx with hx | h0 | h1
      · exact ⟨x,Or.inl hx,y,hy,z⟩
      · have z1:=z.2.1
        have z2:=z.2.2
        omega
      · exact ⟨x,Or.inr h1,y,hy,z⟩
    · rintro ⟨x,hx,y,hy,z⟩
      exact ⟨x,hx.elim Or.inl (fun h=>Or.inr (Or.inr h)),y,hy,z⟩

theorem bad_insert_right_high (pat : Pattern) (a b m : Nat) (h : b≤m) (l u v : List Nat) :
    bad pat a b l (u++m::v) ↔ bad pat a b l (u++v) := by
  cases pat with
  | right => exact increasingInside_insert_high a b m h u v
  | left =>
    simp only [bad,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨x,hx,y,hy,z⟩
      rcases hy with hy | h0 | h1
      · exact ⟨x,hx,y,Or.inl hy,z⟩
      · have z2:=z.2.2
        omega
      · exact ⟨x,hx,y,Or.inr h1,z⟩
    · rintro ⟨x,hx,y,hy,z⟩
      exact ⟨x,hx,y,hy.elim Or.inl (fun h=>Or.inr (Or.inr h)),z⟩

theorem increasingInside_mono (a b m : Nat) (h : b≤m) (r : List Nat) :
    increasingInside a b r → increasingInside a m r := by
  induction r with
  | nil => exact id
  | cons x r ih =>
    simp only [increasingInside]
    rintro (⟨y,hy,ax,xy,yb⟩ | h)
    · exact Or.inl ⟨y,hy,ax,xy,by omega⟩
    · exact Or.inr (ih h)

theorem increasingInside_cons_weak (a b x : Nat) (r : List Nat) :
    increasingInside a b r → increasingInside a b (x::r) := Or.inr

theorem bad_raise_and_cons (pat : Pattern) (a b m : Nat) (h : b≤m) (l r : List Nat) :
    bad pat a b l r → bad pat a m l (b::r) := by
  cases pat with
  | right =>
    exact fun h₀=>increasingInside_cons_weak _ _ _ _ (increasingInside_mono a b m h r h₀)
  | left =>
    intro h₀
    obtain ⟨x,hx,y,hy,ax,xy,yb⟩ := h₀
    exact ⟨x,hx,y,List.mem_cons_of_mem _ hy,ax,xy,by omega⟩

theorem increasingInside_bad_upper (a b : Nat) (h : b≤a) (r : List Nat) :
    ¬increasingInside a b r := by
  induction r with
  | nil => exact id
  | cons x t ih =>
    simp only [increasingInside,not_or]
    exact ⟨by rintro ⟨y,_,_,_,_⟩; omega,ih⟩

theorem bad_upper (pat : Pattern) (a b : Nat) (h : b≤a) (l r : List Nat) :
    ¬bad pat a b l r := by
  cases pat with
  | right => exact increasingInside_bad_upper _ _ h _
  | left => rintro ⟨x,_,y,_,_,_,_⟩; omega

theorem safe_cons_cons (pat : Pattern) (l t : List Nat) (a b : Nat) :
    safe pat l (a::b::t) ↔ ¬bad pat a b l t ∧ safe pat (a::l) (b::t) := Iff.rfl

theorem safe_prefix_insert (pat : Pattern) (m : Nat) (u v w : List Nat)
    (h : ∀ x∈w, x≤m) :
    safe pat (u++m::v) w ↔ safe pat (u++v) w := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [safe_cons_cons,safe_cons_cons,bad_insert_left_high _ _ _ _ (h b (by simp))]
      exact and_congr_right' (ih (a::u) (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem safe_insert_max (pat : Pattern) (l : List Nat) (m : Nat) (u v : List Nat)
    (h : ∀ x∈u++v, x≤m) :
    safe pat l (u++m::v) ↔ safe pat l (u++v) ∧ insertGate pat l m v u := by
  induction u generalizing l with
  | nil =>
    simp only [List.nil_append]
    cases v with
    | nil => simp [safe,insertGate]
    | cons b v =>
      rw [safe_cons_cons]
      have e := safe_prefix_insert pat m [] l (b::v) h
      change safe pat (m::l) (b::v) ↔ safe pat l (b::v) at e
      rw [e]
      have hb := bad_upper pat m b (h b (by simp)) l v
      simp [hb,insertGate]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [safe,insertGate]
      | cons b v =>
        change (¬bad pat a m l (b::v) ∧ safe pat (a::l) (m::b::v)) ↔
          (¬bad pat a b l v ∧ safe pat (a::l) (b::v)) ∧ ¬bad pat a m l (b::v)
        rw [safe_cons_cons]
        have e := safe_prefix_insert pat m [] (a::l) (b::v) (fun x hx=>h x (List.mem_cons_of_mem _ hx))
        change safe pat (m::a::l) (b::v) ↔ safe pat (a::l) (b::v) at e
        rw [e]
        have hb := bad_upper pat m b (h b (by simp)) (a::l) v
        simp only [hb,not_false_eq_true,true_and]
        constructor
        · rintro ⟨hA,hB⟩
          exact ⟨⟨fun z=>hA (bad_raise_and_cons _ _ _ _ (h b (by simp)) _ _ z),hB⟩,hA⟩
        · rintro ⟨⟨_,hB⟩,hA⟩
          exact ⟨hA,hB⟩
    | cons b u =>
      change (¬bad pat a b l (u++m::v) ∧ safe pat (a::l) ((b::u)++m::v)) ↔
        (¬bad pat a b l (u++v) ∧ safe pat (a::l) ((b::u)++v)) ∧ insertGate pat (a::l) m v (b::u)
      rw [bad_insert_right_high _ _ _ _ (h b (by simp)),ih (a::l)
        (fun x hx=>h x (List.mem_cons_of_mem _ hx)),and_assoc]


def increasingAbove (a : Nat) : List Nat → Prop
  | [] => False
  | x::t => (∃ y∈t, a<x ∧ x<y) ∨ increasingAbove a t

def threat (pat : Pattern) (a : Nat) (l r : List Nat) : Prop :=
  match pat with
  | .left => ∃ x∈l, ∃ y∈r, a<x ∧ x<y
  | .right => increasingAbove a r

theorem increasingInside_unbound (a b : Nat) (r : List Nat) (h : ∀ x∈r,x<b) :
    increasingInside a b r ↔ increasingAbove a r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [increasingInside,increasingAbove]
    rw [ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))]
    apply or_congr_left
    constructor
    · rintro ⟨y,hy,ax,xy,_⟩
      exact ⟨y,hy,ax,xy⟩
    · rintro ⟨y,hy,ax,xy⟩
      exact ⟨y,hy,ax,xy,h y (List.mem_cons_of_mem _ hy)⟩

theorem bad_unbound (pat : Pattern) (a m : Nat) (l r : List Nat)
    (h : ∀ y∈r,y<m) : bad pat a m l r ↔ threat pat a l r := by
  cases pat with
  | right => exact increasingInside_unbound _ _ _ h
  | left =>
    constructor
    · rintro ⟨x,hx,y,hy,ax,xy,_⟩
      exact ⟨x,hx,y,hy,ax,xy⟩
    · rintro ⟨x,hx,y,hy,ax,xy⟩
      exact ⟨x,hx,y,hy,ax,xy,h y hy⟩

theorem increasingAbove_prefix_insert_high (a m : Nat) (u v : List Nat)
    (h : ∀ y∈u++v,y<m) :
    increasingAbove a (u++m::v) ↔
      increasingAbove a (u++v) ∨ ∃ x∈u,a<x := by
  induction u with
  | nil =>
    simp only [List.nil_append,increasingAbove,List.not_mem_nil,false_and,exists_false,or_false]
    apply or_iff_right_iff_imp.mpr
    rintro ⟨y,hy,_,my⟩
    have yy := h y (by simpa using hy)
    omega
  | cons x u ih =>
    simp only [List.cons_append,increasingAbove,List.mem_append,List.mem_cons]
    rw [ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
    have e : (∃ y, (y∈u ∨ y=m ∨ y∈v) ∧ a<x ∧ x<y) ↔
        (∃ y, (y∈u ∨ y∈v) ∧ a<x ∧ x<y) ∨ a<x := by
      constructor
      · rintro ⟨y,(hy|hy|hy),ax,xy⟩
        · exact Or.inl ⟨y,Or.inl hy,ax,xy⟩
        · exact Or.inr ax
        · exact Or.inl ⟨y,Or.inr hy,ax,xy⟩
      · rintro (⟨y,(hy|hy),ax,xy⟩|ax)
        · exact ⟨y,Or.inl hy,ax,xy⟩
        · exact ⟨y,Or.inr (Or.inr hy),ax,xy⟩
        · exact ⟨m,Or.inr (Or.inl rfl),ax,h x (by simp)⟩
    rw [e]
    have ex : (∃ z, (z=x ∨ z∈u) ∧ a<z) ↔ a<x ∨ ∃ z∈u,a<z := by
      constructor
      · rintro ⟨z,(rfl|hz),az⟩
        · exact Or.inl az
        · exact Or.inr ⟨z,hz,az⟩
      · rintro (ax|⟨z,hz,az⟩)
        · exact ⟨x,Or.inl rfl,ax⟩
        · exact ⟨z,Or.inr hz,az⟩
    rw [ex]
    simp only [or_assoc,or_left_comm,or_comm]

theorem threat_right_insert_left (a m : Nat) (l u v : List Nat) (h : ∀ x∈l,x<m) :
    threat .left a l (u++m::v) ↔
      threat .left a l (u++v) ∨ ∃ x∈l,a<x := by
  constructor
  · rintro ⟨x,hx,y,hy,ax,xy⟩
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hu | he | hv
    · exact Or.inl ⟨x,hx,y,List.mem_append.mpr (Or.inl hu),ax,xy⟩
    · exact Or.inr ⟨x,hx,ax⟩
    · exact Or.inl ⟨x,hx,y,List.mem_append.mpr (Or.inr hv),ax,xy⟩
  · rintro (⟨x,hx,y,hy,ax,xy⟩ | ⟨x,hx,ax⟩)
    · exact ⟨x,hx,y,(List.mem_append.mp hy).elim
        (fun z=>List.mem_append.mpr (Or.inl z))
        (fun z=>List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ z))),ax,xy⟩
    · exact ⟨x,hx,m,List.mem_append.mpr (Or.inr List.mem_cons_self),ax,h x hx⟩

theorem threat_left_insert_high (pat : Pattern) (a m : Nat) (l u r : List Nat) (h : ∀ y∈r,y<m) :
    threat pat a (l++m::u) r ↔ threat pat a (l++u) r := by
  rw [←bad_unbound _ _ m _ _ h,←bad_unbound _ _ m _ _ h]
  exact bad_insert_left_high pat a m m (Nat.le_refl _) l u r

theorem threat_antitone (pat : Pattern) (a b : Nat) (h : a≤b) (l r : List Nat) :
    threat pat b l r → threat pat a l r := by
  cases pat with
  | left =>
    rintro ⟨x,hx,y,hy,bx,xy⟩
    exact ⟨x,hx,y,hy,by omega,xy⟩
  | right =>
    induction r with
    | nil => exact id
    | cons x r ih =>
      simp only [threat,increasingAbove] at ih ⊢
      rintro (⟨y,hy,bx,xy⟩|hb)
      · exact Or.inl ⟨y,hy,by omega,xy⟩
      · exact Or.inr (ih hb)


instance increasingAboveDec (a : Nat) (r : List Nat) : Decidable (increasingAbove a r) :=
  match r with
  | [] => isFalse id
  | x::r =>
    let _ := increasingAboveDec a r
    let _ := List.decidableBEx (fun y=>a<x ∧ x<y) r
    inferInstanceAs (Decidable ((∃ y∈r,a<x ∧ x<y) ∨ increasingAbove a r))

instance threatDec (pat : Pattern) (a : Nat) (l r : List Nat) : Decidable (threat pat a l r) :=
  match pat with
  | .right => increasingAboveDec a r
  | .left =>
    letI (x : Nat) := List.decidableBEx (fun y=>a<x ∧ x<y) r
    List.decidableBEx (fun x=>∃ y∈r,a<x ∧ x<y) l

def activeWord (pat : Pattern) (l : List Nat) : List Nat → List Nat
  | [] => []
  | a::r =>
    if threat pat a l r then activeWord pat (a::l) r else a::activeWord pat (a::l) r

def previousGreater (a : Nat) (l : List Nat) : Prop := ∃ x∈l,a<x
instance previousGreaterDec (a : Nat) (l : List Nat) : Decidable (previousGreater a l) :=
  List.decidableBEx (a<·) l

def prefixKeep (pat : Pattern) (a : Nat) (l u v : List Nat) : Prop :=
  match pat with
  | .left => ¬previousGreater a l
  | .right => ¬threat .right a l (u++v) ∧ ¬previousGreater a u

instance prefixKeepDec (pat : Pattern) (a : Nat) (l u v : List Nat) :
    Decidable (prefixKeep pat a l u v) :=
  match pat with
  | .left => inferInstanceAs (Decidable (¬previousGreater a l))
  | .right => inferInstanceAs (Decidable (¬threat .right a l (u++v) ∧ ¬previousGreater a u))

def retainedPrefix (pat : Pattern) (l v : List Nat) : List Nat → List Nat
  | [] => []
  | a::u =>
    if prefixKeep pat a l u v then a::retainedPrefix pat (a::l) v u
    else retainedPrefix pat (a::l) v u

theorem threat_insert_right_iff_keep (pat : Pattern) (a m : Nat) (l u v : List Nat)
    (hl : ∀ x∈l,x<m) (hr : ∀ x∈u++v,x<m) :
    ¬threat pat a l (u++m::v) ↔ prefixKeep pat a l u v := by
  cases pat with
  | left =>
    rw [threat_right_insert_left a m l u v hl]
    change ¬(threat .left a l (u++v) ∨ previousGreater a l) ↔ ¬previousGreater a l
    constructor
    · exact fun h e=>h (Or.inr e)
    · intro h
      rintro (⟨x,hx,_,_,ax,_⟩|hx)
      · exact h ⟨x,hx,ax⟩
      · exact h hx
  | right =>
    change ¬increasingAbove a (u++m::v) ↔ _
    rw [increasingAbove_prefix_insert_high _ _ _ _ hr]
    exact not_or

theorem activeWord_prefix_high (pat : Pattern) (m : Nat) (l u r : List Nat)
    (h : ∀ x∈r,x<m) :
    activeWord pat (l++m::u) r=activeWord pat (l++u) r := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    simp only [activeWord,threat_left_insert_high _ _ _ _ _ _ (fun x hx=>h x (List.mem_cons_of_mem _ hx))]
    have e := ih (a::l) (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append] at e
    rw [e]

theorem activeWord_insert (pat : Pattern) (m : Nat) (l u v : List Nat)
    (hl : ∀ x∈l,x<m) (h : ∀ x∈u++v,x<m) :
    activeWord pat l (u++m::v) =
      retainedPrefix pat l v u ++ m::activeWord pat (u.reverse++l) v := by
  induction u generalizing l with
  | nil =>
    have hn : ¬threat pat m l v := by
      rw [←bad_unbound _ _ m _ _ (show ∀ x∈v,x<m from h)]
      exact bad_upper _ _ _ (Nat.le_refl _) _ _
    have e := activeWord_prefix_high pat m [] l v (show ∀ x∈v,x<m from h)
    simp only [List.nil_append,activeWord,ite_eq_right hn,retainedPrefix,List.reverse_nil]
    simp only [List.nil_append] at e
    rw [e]
  | cons a u ih =>
    have ht : ∀ x∈u++v,x<m := fun x hx=>h x (List.mem_cons_of_mem _ hx)
    have hla : ∀ x∈a::l,x<m := by
      intro x hx
      rcases List.mem_cons.mp hx with ex | hx
      · exact h x (by simp [ex])
      · exact hl x hx
    have keep := threat_insert_right_iff_keep pat a m l u v hl ht
    have eq : (a::u).reverse++l=u.reverse++a::l := by simp
    simp only [List.cons_append,activeWord,retainedPrefix,eq]
    rw [ih (a::l) hla ht]
    by_cases b : threat pat a l (u++m::v)
    · have k : ¬prefixKeep pat a l u v := fun hh=>keep.mpr hh b
      simp only [b,k,ite_true,ite_false]
    · rw [ite_eq_right b,ite_eq_left (keep.mp b),List.cons_append]


def activePrefix (pat : Pattern) (l r : List Nat) : List Nat → List Nat
  | [] => []
  | a::t =>
    if threat pat a l (t++r) then activePrefix pat (a::l) r t
    else a::activePrefix pat (a::l) r t

def recordsRight : List Nat → List Nat
  | [] => []
  | a::u => if previousGreater a u then recordsRight u else a::recordsRight u

def recordsLeft (l : List Nat) : List Nat → List Nat
  | [] => []
  | a::u => if previousGreater a l then recordsLeft (a::l) u else a::recordsLeft (a::l) u

theorem activeWord_append (pat : Pattern) (l u v : List Nat) :
    activeWord pat l (u++v)=activePrefix pat l v u++activeWord pat (u.reverse++l) v := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    have e : (a::u).reverse++l=u.reverse++a::l := by simp
    simp only [List.cons_append,activeWord,activePrefix,e,ih]
    split <;> rfl

theorem activePrefix_right_independent (l l' u r : List Nat) :
    activePrefix .right l r u=activePrefix .right l' r u := by
  induction u generalizing l l' with
  | nil => rfl
  | cons a u ih =>
    simp only [activePrefix,threat,ih (a::l) (a::l')]

theorem activePrefix_subset (pat : Pattern) (l u r : List Nat) :
    activePrefix pat l r u ⊆ u := by
  induction u generalizing l with
  | nil => exact List.Subset.refl _
  | cons a u ih =>
    intro x hx
    rw [activePrefix] at hx
    by_cases e : threat pat a l (u++r)
    · rw [ite_eq_left e] at hx
      exact List.mem_cons_of_mem _ (ih (a::l) hx)
    · rw [ite_eq_right e] at hx
      exact (List.mem_cons.mp hx).elim (fun h=>List.mem_cons.mpr (Or.inl h))
        (fun h=>List.mem_cons_of_mem _ (ih (a::l) h))

theorem increasingAbove_append_left (a : Nat) (u v : List Nat) :
    increasingAbove a v → increasingAbove a (u++v) := by
  induction u with
  | nil => exact id
  | cons b u ih => exact fun h=>Or.inr (ih h)

theorem greater_active_right (a : Nat) (l u r : List Nat) (ha : ¬increasingAbove a (u++r)) :
    ∀ b∈u, a<b → b∈activePrefix .right l r u := by
  induction u generalizing l with
  | nil => simp
  | cons x u ih =>
    have hn : ¬increasingAbove a (u++r) := fun h=>ha (Or.inr h)
    intro b hb ab
    rcases List.mem_cons.mp hb with rfl | hb
    · have nx : ¬threat .right b l (u++r) := fun z=>hn (threat_antitone .right a b (by omega) l _ z)
      rw [activePrefix,ite_eq_right nx]
      exact List.mem_cons_self
    · have e := ih (x::l) hn b hb ab
      rw [activePrefix]
      split
      · exact e
      · exact List.mem_cons_of_mem _ e

theorem greater_equiv_right (a : Nat) (l u r : List Nat) (h : ¬threat .right a l (u++r)) :
    previousGreater a (activePrefix .right (a::l) r u) ↔ previousGreater a u := by
  constructor
  · rintro ⟨b,hb,ab⟩
    exact ⟨b,activePrefix_subset _ _ _ _ hb,ab⟩
  · rintro ⟨b,hb,ab⟩
    exact ⟨b,greater_active_right a (a::l) u r h b hb ab,ab⟩

theorem retainedPrefix_right_records (l r u : List Nat) :
    retainedPrefix .right l r u=recordsRight (activePrefix .right l r u) := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    rw [retainedPrefix,activePrefix,ih]
    by_cases e : threat .right a l (u++r)
    · rw [ite_eq_left e,ite_eq_right (fun h=>(show ¬threat .right a l (u++r) from h.1) e)]
    · rw [ite_eq_right e,recordsRight]
      have g := greater_equiv_right a l u r e
      by_cases hx : previousGreater a u
      · have v : ¬prefixKeep .right a l u r := fun z=>z.2 hx
        rw [ite_eq_right v,ite_eq_left (g.mpr hx)]
      · have v : prefixKeep .right a l u r := ⟨e,hx⟩
        rw [ite_eq_left v,ite_eq_right (fun z=>hx (g.mp z))]

theorem retainedPrefix_left_records (l r u : List Nat) :
    retainedPrefix .left l r u=recordsLeft l u := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    rw [retainedPrefix,recordsLeft,ih]
    by_cases h : previousGreater a l
    · rw [ite_eq_right (show ¬prefixKeep .left a l u r from fun n=>n h),ite_eq_left h]
    · rw [ite_eq_left (show prefixKeep .left a l u r from h),ite_eq_right h]


instance increasingInsideDec (a b : Nat) (r : List Nat) : Decidable (increasingInside a b r) :=
  match r with
  | [] => isFalse id
  | x::r =>
    let _ := increasingInsideDec a b r
    let _ := List.decidableBEx (fun y=>a<x ∧ x<y ∧ y<b) r
    inferInstanceAs (Decidable ((∃ y∈r,a<x ∧ x<y ∧ y<b) ∨ increasingInside a b r))

instance badDec (pat : Pattern) (a b : Nat) (l r : List Nat) : Decidable (bad pat a b l r) :=
  match pat with
  | .right => increasingInsideDec a b r
  | .left =>
    letI (x : Nat) := List.decidableBEx (fun y=>a<x ∧ x<y ∧ y<b) r
    List.decidableBEx (fun x=>∃ y∈r,a<x ∧ x<y ∧ y<b) l

instance safeDec (pat : Pattern) (l w : List Nat) : Decidable (safe pat l w) :=
  match w with
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a::b::t =>
    let _ := safeDec pat (a::l) (b::t)
    inferInstanceAs (Decidable (¬bad pat a b l t ∧ safe pat (a::l) (b::t)))

instance avoidsDec (pat : Pattern) (w : List Nat) : Decidable (avoids pat w) :=
  safeDec pat [] w

def maximumChildren (pat : Pattern) (m : Nat) (w : List Nat) : List (List Nat) :=
  (((List.range (w.length+1)).map (fun j=>w.take j++m::w.drop j)).filter
    (fun v=>decide (avoids pat v)))

def literalPool (pat : Pattern) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (literalPool pat n).flatMap (maximumChildren pat n)

theorem word_insert_iff_perm (u v : List Nat) (m : Nat) :
    (u++m::v).Perm (List.range (m+1)) ↔ (u++v).Perm (List.range m) := by
  rw [List.range_succ]
  have a : (u++m::v).Perm (m::(u++v)) := List.perm_middle
  have b : (List.range m++[m]).Perm (m::List.range m) := by
    simp
  constructor
  · intro p
    exact (a.symm.trans (p.trans b)).cons_inv
  · intro p
    exact a.trans ((p.cons m).trans b.symm)

theorem split_at_mem {α : Type} (m : α) (w : List α) (h : m∈w) :
    ∃ u v, w=u++m::v := by
  induction w with
  | nil => simp at h
  | cons x t ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨[],t,rfl⟩
    · obtain ⟨u,v,e⟩ := ih hx
      exact ⟨x::u,v,congrArg (x::·) e⟩

theorem literalPool_exact (pat : Pattern) (n : Nat) (w : List Nat) :
    w∈literalPool pat n ↔ w.Perm (List.range n) ∧ avoids pat w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      have e : w=[] := by simpa [literalPool] using h
      subst w
      exact ⟨List.Perm.refl _,trivial⟩
    · rintro ⟨h,_⟩
      have z := h.length_eq
      simp [literalPool] at z ⊢
      exact z
  | succ n ih =>
    rw [literalPool,List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,hw⟩
      obtain ⟨_,av⟩ := List.mem_filter.mp hw
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
      refine ⟨(word_insert_iff_perm _ _ _).mpr ?_,of_decide_eq_true av⟩
      rw [List.take_append_drop]
      exact (ih u).mp hu |>.1
    · rintro ⟨hp,ha⟩
      have hn : n∈w := hp.symm.subset (List.mem_range.mpr (by omega))
      obtain ⟨u,v,rfl⟩ := split_at_mem n w hn
      have bp := (word_insert_iff_perm u v n).mp hp
      have lt : ∀ x∈u++v,x≤n := fun x hx=>Nat.le_of_lt (List.mem_range.mp (bp.subset hx))
      have av : avoids pat (u++v) := (safe_insert_max pat [] n u v lt).mp ha |>.1
      refine ⟨u++v,(ih _).mpr ⟨bp,av⟩,List.mem_filter.mpr ⟨?_,decide_eq_true ha⟩⟩
      apply List.mem_map.mpr
      exact ⟨u.length,List.mem_range.mpr (by simp only [List.length_append]; omega),by simp⟩


theorem split_unique_of_absent {α : Type} (m : α) (u v x y : List α)
    (hu : m∉u) (hx : m∉x) (h : u++m::v=x++m::y) : u=x ∧ v=y := by
  induction u generalizing x with
  | nil =>
    cases x with
    | nil => simpa using h
    | cons a x =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      exact False.elim (hx (List.mem_cons.mpr (Or.inl h.1)))
  | cons a u ih =>
    cases x with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      exact False.elim (hu (List.mem_cons.mpr (Or.inl h.1.symm)))
    | cons b x =>
      simp only [List.cons_append,List.cons.injEq] at h
      have hh := ih x (fun h=>hu (List.mem_cons_of_mem _ h)) (fun h=>hx (List.mem_cons_of_mem _ h)) h.2
      rw [h.1,hh.1,hh.2]
      exact ⟨rfl,rfl⟩

theorem absent_take {α : Type} (m : α) (w : List α) (j : Nat) (h : m∉w) :
    m∉w.take j := by
  exact fun hm=>h (List.mem_of_mem_take hm)

theorem maximumChildren_nodup (pat : Pattern) (m : Nat) (w : List Nat) (h : m∉w) :
    (maximumChildren pat m w).Nodup := by
  unfold maximumChildren
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj hij e
  have eq := (split_unique_of_absent m _ _ _ _ (absent_take m w i h) (absent_take m w j h) e).1
  have len := congrArg List.length eq
  rw [List.length_take,List.length_take,
    Nat.min_eq_left (by have h:=List.mem_range.mp hi; omega),
    Nat.min_eq_left (by have h:=List.mem_range.mp hj; omega)] at len
  exact hij len

theorem maximumChildren_unique_parent (pat : Pattern) (m : Nat) (a b c : List Nat)
    (ha : m∉a) (hb : m∉b)
    (h1 : c∈maximumChildren pat m a) (h2 : c∈maximumChildren pat m b) : a=b := by
  obtain ⟨i,_,e1⟩ := List.mem_map.mp (List.mem_filter.mp h1).1
  obtain ⟨j,_,e2⟩ := List.mem_map.mp (List.mem_filter.mp h2).1
  have e := split_unique_of_absent m _ _ _ _ (absent_take m a i ha) (absent_take m b j hb) (e1.trans e2.symm)
  rw [←List.take_append_drop i a,←List.take_append_drop j b,e.1,e.2]

theorem literalPool_nodup (pat : Pattern) (n : Nat) : (literalPool pat n).Nodup := by
  induction n with
  | zero => simp [literalPool]
  | succ n ih =>
    rw [literalPool,List.Nodup,List.pairwise_flatMap]
    have absent (a : List Nat) (ha : a∈literalPool pat n) : n∉a := by
      intro h
      have w := ((literalPool_exact pat n a).mp ha).1.subset h
      have nr := List.mem_range.mp w
      omega
    constructor
    · exact fun a ha=>maximumChildren_nodup pat n a (absent a ha)
    · refine List.Pairwise.imp_of_mem ?_ ih
      intro a b ha hb neq x hx y hy e
      subst y
      exact neq (maximumChildren_unique_parent pat n a b x (absent a ha) (absent b hb) hx hy)


/-- All active sites after a word entry, stored as the physical split of
that word. The left-context parameter is not part of the split. -/
def entrySites (pat : Pattern) (l : List Nat) : List Nat → List (List Nat × List Nat)
  | [] => []
  | a::r =>
    let rest := (entrySites pat (a::l) r).map (fun x=>(a::x.1,x.2))
    if threat pat a l r then rest else ([a],r)::rest

def entrySplits : List Nat → List (List Nat × List Nat)
  | [] => []
  | a::r => ([a],r)::(entrySplits r).map (fun x=>(a::x.1,x.2))

def compressSplit (pat : Pattern) (l : List Nat) (uv : List Nat × List Nat) :
    List Nat × List Nat :=
  (activePrefix pat l uv.2 uv.1,activeWord pat (uv.1.reverse++l) uv.2)

theorem entrySites_are_splits (pat : Pattern) (l w : List Nat) :
    ∀ p∈entrySites pat l w,p.1++p.2=w := by
  induction w generalizing l with
  | nil => simp [entrySites]
  | cons a w ih =>
    intro p h
    rw [entrySites] at h
    have aux : ∀ p∈(entrySites pat (a::l) w).map (fun x=>(a::x.1,x.2)),p.1++p.2=a::w := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      change a::(x.1++x.2)=a::w
      rw [ih (a::l) x hx]
    by_cases h₀ : threat pat a l w
    · rw [ite_eq_left h₀] at h
      exact aux p h
    · rw [ite_eq_right h₀] at h
      rcases List.mem_cons.mp h with rfl|hm
      · rfl
      · exact aux p hm

theorem compressed_entry_sites (pat : Pattern) (l w : List Nat) :
    (entrySites pat l w).map (compressSplit pat l) = entrySplits (activeWord pat l w) := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    have e (p : List Nat × List Nat) (hp : p∈entrySites pat (a::l) w) :
        compressSplit pat l (a::p.1,p.2) =
          let q := compressSplit pat (a::l) p
          ((if threat pat a l w then q.1 else a::q.1),q.2) := by
      have z := entrySites_are_splits pat (a::l) w p hp
      simp [compressSplit,activePrefix,z]
    have E : ((entrySites pat (a::l) w).map (fun x=>(a::x.1,x.2))).map (compressSplit pat l) =
        ((entrySites pat (a::l) w).map (compressSplit pat (a::l))).map
          (fun q=>((if threat pat a l w then q.1 else a::q.1),q.2)) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      exact e
    rw [entrySites,activeWord]
    by_cases h : threat pat a l w
    · rw [ite_eq_left h,ite_eq_left h,E,ih]
      simp [h]
    · rw [ite_eq_right h,ite_eq_right h,List.map_cons,E,ih,entrySplits]
      simp [compressSplit,activePrefix,h]


theorem entrySites_prefix_nonempty (pat : Pattern) (l w : List Nat) (uv : List Nat × List Nat)
    (h : uv∈entrySites pat l w) : uv.1≠[] := by
  cases w with
  | nil => simp [entrySites] at h
  | cons a w =>
    rw [entrySites] at h
    split at h
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      simp
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
        simp

def physicalSites (pat : Pattern) (l w : List Nat) : List (List Nat × List Nat) :=
  ([],w)::entrySites pat l w

theorem gate_iff_physical_site (pat : Pattern) (l u v : List Nat) (m : Nat)
    (h : ∀ x∈v,x<m) :
    insertGate pat l m v u ↔ (u,v)∈physicalSites pat l (u++v) := by
  induction u generalizing l with
  | nil => simp [insertGate,physicalSites]
  | cons a u ih =>
    have eq : ((a::u,v)∈(entrySites pat (a::l) (u++v)).map (fun x=>(a::x.1,x.2))) ↔
        (u,v)∈entrySites pat (a::l) (u++v) := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨⟨r,s⟩,hr,hx⟩
        simp only [Prod.mk.injEq,List.cons.injEq,true_and] at hx
        simpa only [hx.1,hx.2] using hr
      · intro h
        exact ⟨(u,v),h,rfl⟩
    rw [physicalSites]
    simp only [List.mem_cons,Prod.mk.injEq,List.cons_ne_nil,false_and,false_or,List.cons_append,entrySites]
    by_cases t : threat pat a l (u++v)
    · rw [ite_eq_left t,eq]
      cases u with
      | nil =>
        rw [insertGate,bad_unbound _ _ _ _ _ h]
        have no : ([],v)∉entrySites pat (a::l) v :=
          fun e=>entrySites_prefix_nonempty _ _ _ _ e rfl
        simp [show threat pat a l v from t,no]
      | cons b u =>
        simpa [insertGate,physicalSites] using ih (a::l)
    · rw [ite_eq_right t]
      simp only [List.mem_cons,Prod.mk.injEq,List.cons.injEq,true_and,eq]
      cases u with
      | nil =>
        rw [insertGate,bad_unbound _ _ _ _ _ h]
        simp [show ¬threat pat a l v from t]
      | cons b u => simpa [insertGate,physicalSites] using ih (a::l)

theorem physicalSites_are_splits (pat : Pattern) (l w : List Nat) (p : List Nat × List Nat)
    (h : p∈physicalSites pat l w) : p.1++p.2=w := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · exact entrySites_are_splits pat l w p h

theorem entrySites_nodup (pat : Pattern) (l w : List Nat) : (entrySites pat l w).Nodup := by
  induction w generalizing l with
  | nil => simp [entrySites]
  | cons a w ih =>
    have nd : ((entrySites pat (a::l) w).map (fun x=>(a::x.1,x.2))).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      refine (ih (a::l)).imp ?_
      rintro ⟨u,v⟩ ⟨r,s⟩ ne h
      simp only [Prod.mk.injEq,List.cons.injEq,true_and] at h
      exact ne (Prod.ext h.1 h.2)
    rw [entrySites]
    split
    · exact nd
    · rw [List.nodup_cons]
      refine ⟨fun h=>?_,nd⟩
      obtain ⟨⟨r,s⟩,hs,e⟩ := List.mem_map.mp h
      simp at e
      exact entrySites_prefix_nonempty _ _ _ _ hs e.1

theorem physicalSites_nodup (pat : Pattern) (l w : List Nat) : (physicalSites pat l w).Nodup := by
  rw [physicalSites,List.nodup_cons]
  exact ⟨fun h=>entrySites_prefix_nonempty _ _ _ _ h rfl,entrySites_nodup _ _ _⟩

theorem maximumChildren_by_sites (pat : Pattern) (m : Nat) (w : List Nat)
    (h : ∀ x∈w,x<m) (av : avoids pat w) :
    (maximumChildren pat m w).Perm
      ((physicalSites pat [] w).map (fun p=>p.1++m::p.2)) := by
  have absent : m∉w := fun hm=>Nat.lt_irrefl m (h m hm)
  have nd : ((physicalSites pat [] w).map (fun p=>p.1++m::p.2)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (physicalSites_nodup pat [] w)
    intro p q hp hq ne e
    have S := physicalSites_are_splits pat [] w p hp
    have T := physicalSites_are_splits pat [] w q hq
    have p0 : m∉p.1 := fun hm=>absent (S ▸ List.mem_append.mpr (Or.inl hm))
    have q0 : m∉q.1 := fun hm=>absent (T ▸ List.mem_append.mpr (Or.inl hm))
    have z := split_unique_of_absent m _ _ _ _ p0 q0 e
    exact ne (Prod.ext z.1 z.2)
  apply (List.perm_ext_iff_of_nodup (maximumChildren_nodup pat m w absent) nd).mpr
  intro v
  constructor
  · intro hv
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    let u := w.take j
    let t := w.drop j
    have z : u++t=w := List.take_append_drop _ _
    have ubl : ∀ x∈u++t,x≤m := fun x hx=>Nat.le_of_lt (h x (z ▸ hx))
    have tbl : ∀ x∈t,x<m := fun x hx=>h x (z ▸ List.mem_append.mpr (Or.inr hx))
    have active := ((safe_insert_max pat [] m u t ubl).mp (of_decide_eq_true hb)).2
    refine List.mem_map.mpr ⟨(u,t),?_,rfl⟩
    rw [←z]
    exact (gate_iff_physical_site pat [] u t m tbl).mp active
  · intro hv
    obtain ⟨⟨u,t⟩,hb,rfl⟩ := List.mem_map.mp hv
    have z := physicalSites_are_splits pat [] w (u,t) hb
    change u++t=w at z
    have ubl : ∀ x∈u++t,x≤m := fun x hx=>Nat.le_of_lt (h x (z ▸ hx))
    have tbl : ∀ x∈t,x<m := fun x hx=>h x (z ▸ List.mem_append.mpr (Or.inr hx))
    have gate := (gate_iff_physical_site pat [] u t m tbl).mpr (z.symm ▸ hb)
    have safe := (safe_insert_max pat [] m u t ubl).mpr ⟨z.symm ▸ av,gate⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨u.length,?_,?_⟩,decide_eq_true (show avoids pat _ from safe)⟩
    · rw [←z]
      simp only [List.mem_range,List.length_append]
      omega
    · rw [←z,List.take_left,List.drop_left]


theorem greater_cons (a b : Nat) (l : List Nat) :
    previousGreater a (b::l) ↔ a<b ∨ previousGreater a l := by
  constructor
  · rintro ⟨x,hx,h⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl h
    · exact Or.inr ⟨x,hx,h⟩
  · rintro (h|⟨x,hx,e⟩)
    · exact ⟨b,List.mem_cons_self,h⟩
    · exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

theorem recordsLeft_activePrefix (l q r u : List Nat)
    (H : ∀ x, previousGreater x l ↔ previousGreater x q) :
    recordsLeft l u=recordsLeft q (activePrefix .left l r u) := by
  induction u generalizing l q with
  | nil => rfl
  | cons a u ih =>
    by_cases z : threat .left a l (u++r)
    · obtain ⟨x,hx,y,hy,ax,xy⟩ := z
      have p : previousGreater a l := ⟨x,hx,ax⟩
      rw [recordsLeft,ite_eq_left p,activePrefix,ite_eq_left (show threat .left a l (u++r) from
        ⟨x,hx,y,hy,ax,xy⟩)]
      apply ih
      intro b
      rw [greater_cons,←H b]
      constructor
      · rintro (ba|e)
        · exact ⟨x,hx,by omega⟩
        · exact e
      · exact Or.inr
    · rw [activePrefix,ite_eq_right z,recordsLeft,recordsLeft]
      have t := ih (a::l) (a::q) (fun b=>by rw [greater_cons,greater_cons,H b])
      by_cases e : previousGreater a l
      · rw [ite_eq_left e,ite_eq_left ((H a).mp e),t]
      · rw [ite_eq_right e,ite_eq_right (fun er=>e ((H a).mpr er)),t]

def recordOperator (pat : Pattern) (u : List Nat) : List Nat :=
  match pat with
  | .left => recordsLeft [] u
  | .right => recordsRight u

def wordChildren (pat : Pattern) (m : Nat) (w : List Nat) : List (List Nat) :=
  (([],w)::entrySplits w).map (fun p=>recordOperator pat p.1++m::p.2)

theorem physicalSites_compressed (pat : Pattern) (l w : List Nat) :
    (physicalSites pat l w).map (compressSplit pat l) =
      ([],activeWord pat l w)::entrySplits (activeWord pat l w) := by
  rw [physicalSites,List.map_cons,compressed_entry_sites]
  rfl

theorem active_children_transport (pat : Pattern) (m : Nat) (w : List Nat)
    (h : ∀ x∈w,x<m) (av : avoids pat w) :
    ((maximumChildren pat m w).map (activeWord pat [])).Perm
      (wordChildren pat m (activeWord pat [] w)) := by
  refine ((maximumChildren_by_sites pat m w h av).map (activeWord pat [])).trans ?_
  rw [List.map_map,wordChildren,←physicalSites_compressed _ [] w,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro ⟨u,v⟩ hp
  have e : u++v=w := physicalSites_are_splits pat [] w (u,v) hp
  simp only [Function.comp_apply,compressSplit]
  rw [activeWord_insert _ _ _ _ _ (by simp) (fun x hx=>h x (e ▸ hx))]
  congr 1
  cases pat with
  | left =>
    rw [retainedPrefix_left_records]
    exact recordsLeft_activePrefix [] [] v u (fun _=>Iff.rfl)
  | right => exact retainedPrefix_right_records [] v u


def activeWordPool (pat : Pattern) : Nat→List (List Nat)
  | 0 => [[]]
  | n+1 => (activeWordPool pat n).flatMap (wordChildren pat n)

theorem flatMap_perm_blocks {α β : Type} (L : List α) (f g : α→List β)
    (H : ∀ a∈L,(f a).Perm (g a)) :
    (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact (H a List.mem_cons_self).append (ih (fun x hx=>H x (List.mem_cons_of_mem _ hx)))

theorem literalPool_activeWords (pat : Pattern) (n : Nat) :
    ((literalPool pat n).map (activeWord pat [])).Perm (activeWordPool pat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [literalPool,List.map_flatMap,activeWordPool]
    refine (flatMap_perm_blocks _ _ (wordChildren pat n ∘ activeWord pat []) ?_).trans ?_
    · intro w hw
      have h := (literalPool_exact pat n w).mp hw
      exact active_children_transport pat n w (fun x hx=>List.mem_range.mp (h.1.subset hx)) h.2
    · have q := ih.flatMap_right (wordChildren pat n)
      rwa [List.flatMap_map] at q

theorem literal_and_active_counts (pat : Pattern) (n : Nat) :
    (literalPool pat n).length=(activeWordPool pat n).length := by
  have p := (literalPool_activeWords pat n).length_eq
  simpa using p


def allSplits (w : List Nat) : List (List Nat × List Nat) := ([],w)::entrySplits w

theorem allSplits_offsets (w : List Nat) :
    allSplits w=(List.range (w.length+1)).map (fun k=>(w.take k,w.drop k)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,show w.length+1+1=(w.length+1).succ by omega,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map]
    change ([],a::w)::((allSplits w).map (fun p=>(a::p.1,p.2))) = _
    rw [ih,List.map_map]
    rfl

theorem recordsLeft_of_ascending (l u : List Nat) (hu : u.Pairwise (·<·))
    (hl : ∀ a∈u, ∀ b∈l,b≤a) :
    recordsLeft l u=u := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    rw [recordsLeft,ite_eq_right (show ¬previousGreater a l from by
      rintro ⟨x,hx,ax⟩
      have t:=hl a List.mem_cons_self x hx
      omega)]
    congr 1
    apply ih (a::l) (List.pairwise_cons.mp hu).2
    intro b hb x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hu).1 b hb)
    · exact hl b (List.mem_cons_of_mem _ hb) x hx

theorem recordsLeft_of_dominated (l u : List Nat)
    (hl : ∀ a∈u, previousGreater a l) :
    recordsLeft l u=[] := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    rw [recordsLeft,ite_eq_left (hl a List.mem_cons_self)]
    apply ih
    intro b hb
    exact (greater_cons b a l).2 (Or.inr (hl b (List.mem_cons_of_mem _ hb)))

theorem recordsLeft_append (l u v : List Nat) :
    recordsLeft l (u++v)=recordsLeft l u++recordsLeft (u.reverse++l) v := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    have e : (a::u).reverse++l=u.reverse++a::l := by simp
    simp only [List.cons_append,recordsLeft,ih,e]
    split <;> rfl

theorem recordsRight_of_descending (u : List Nat) (h : u.Pairwise (·>·)) :
    recordsRight u=u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [recordsRight,ite_eq_right (show ¬previousGreater a u from by
      rintro ⟨x,hx,ax⟩
      have z:=(List.pairwise_cons.mp h).1 x hx
      omega),ih (List.pairwise_cons.mp h).2]

theorem recordsRight_with_dominant_suffix (u v : List Nat) (x : Nat) (h : x∈v)
    (hh : ∀ a∈u,a<x) :
    recordsRight (u++v)=recordsRight v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,recordsRight,ite_eq_left (show previousGreater a (u++v) from
      ⟨x,List.mem_append.mpr (Or.inr h),hh a List.mem_cons_self⟩)]
    exact ih (fun a ha=>hh a (List.mem_cons_of_mem _ ha))

end LiteralVincular
