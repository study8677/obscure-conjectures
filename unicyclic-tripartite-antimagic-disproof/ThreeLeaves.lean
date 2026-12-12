import Bounds

namespace AntimagicTriangle.ThreeLeaves

abbrev I := Fin 24
abbrev H := Fin 3
abbrev L := Fin 3

def leafV (a : H) (j : L) : I := ⟨3+3*a.val+j.val, by omega⟩
def leafE (a : H) (j : L) : I := ⟨15+3*a.val+j.val, by omega⟩
def hubV (a : H) : I := ⟨a.val, by omega⟩
def joint (a b : H) : I := ⟨11+a.val+b.val, by omega⟩
def other (a b : H) : H := ⟨(3-a.val-b.val)%3, by omega⟩

def smallItems (a b : H) : List I :=
  let c := other a b
  [hubV a,joint a c,leafE a 0,leafE a 1,leafE a 2,
   hubV b,joint b c,leafE b 0,leafE b 1,leafE b 2,joint a b]

def leafItems : List I :=
  (List.ofFn (fun a : H =>
    (List.ofFn (fun j : L => [leafV a j,leafE a j])).flatten)).flatten

def good (f : I → Nat) : Prop :=
  (∀ i, 1 ≤ f i ∧ f i ≤ 24) ∧ ∀ i j, f i=f j → i=j

def W (f : I → Nat) (a : H) : Nat :=
  f (hubV a) + f (leafE a 0) + f (leafE a 1) + f (leafE a 2) +
  ((List.ofFn (fun b : H => if a=b then 0 else f (joint a b))).sum)

def leafW (f : I → Nat) (a : H) (j : L) := f (leafV a j) + f (leafE a j)

theorem small_nodup : ∀ a b : H, a≠b → (smallItems a b).Nodup := by decide
theorem leaf_nodup : leafItems.Nodup := by decide
theorem leaf_len : leafItems.length=18 := by decide

theorem map_nodup {xs : List I} (hx : xs.Nodup) {f : I → Nat} (hf : good f) :
    (xs.map f).Nodup := by
  change List.Pairwise (· ≠ ·) (xs.map f)
  rw [List.pairwise_map]
  exact hx.imp (fun h he => h (hf.2 _ _ he))

theorem leaves_upper {f : I → Nat} (hf : good f) : (leafItems.map f).sum ≤ 279 := by
  apply eighteen_labels (by simp [leaf_len]) (map_nodup leaf_nodup hf)
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact (hf.1 i).2

theorem hub_cases (a : H) : a=0 ∨ a=1 ∨ a=2 := by
  have h : a.val=0 ∨ a.val=1 ∨ a.val=2 := by omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem pair_mass {f : I → Nat} {a b : H} (hab : a≠b) :
    W f a+W f b = ((smallItems a b).map f).sum + f (joint a b) := by
  rcases hub_cases a with ha|ha|ha <;> rcases hub_cases b with hb|hb|hb <;>
    subst a <;> subst b <;> (try contradiction) <;>
    simp [W,smallItems,other,joint, List.ofFn_succ] <;> omega

theorem pair_lower {f : I → Nat} (hf : good f) {a b : H} (hab : a≠b) :
    67 ≤ W f a + W f b := by
  have hx := map_nodup (small_nodup a b hab) hf
  have h := distinct_sum_bound 1 hx (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (hf.1 i).1)
  have hlen : ∀ a b : H, (smallItems a b).length=11 := by decide
  rw [List.length_map,hlen] at h
  change 66 ≤ _ at h
  have he := (hf.1 (joint a b)).1
  rw [pair_mass hab]
  omega

def leafTotal (f : I → Nat) (a : H) := leafW f a 0+leafW f a 1+leafW f a 2

theorem total_mass (f : I → Nat) : (leafItems.map f).sum =
    leafTotal f 0+leafTotal f 1+leafTotal f 2 := by
  simp [leafItems,leafTotal,leafW,List.ofFn_succ]
  omega

theorem local_lower {f : I → Nat} {B : Nat} (a : H)
    (h : ∀ j : L, B≤leafW f a j)
    (bounded : ∀ j : L, f (leafV a j) ≤24) :
    3*(B-24) ≤ W f a := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have b0 := bounded 0; have b1 := bounded 1; have b2 := bounded 2
  simp only [leafW] at h0 h1 h2
  unfold W
  omega

theorem excludes_ordered {f : I → Nat} (hf : good f)
    (a b : H) (hab : a≠b) (hmin : ∀ k, W f a ≤ W f k)
    (hmid : ∀ k, k≠a → W f b ≤ W f k)
    (h : ∀ v j, ∃ k : H, k≠v ∧ leafW f v j = W f k) : False := by
  have hLoc (j : L) : W f b ≤ leafW f a j := by
    obtain ⟨k,hk,he⟩ := h a j
    rw [he]
    exact hmid k hk
  have hAll (v : H) (j : L) : W f a ≤ leafW f v j := by
    obtain ⟨k,_,he⟩ := h v j
    rw [he]
    exact hmin k
  have hGroup (v : H) : 3*W f a ≤ leafTotal f v := by
    unfold leafTotal
    have h0 := hAll v 0
    have h1 := hAll v 1
    have h2 := hAll v 2
    omega
  have hGroupB : 3*W f b ≤ leafTotal f a := by
    unfold leafTotal
    have h0 := hLoc 0
    have h1 := hLoc 1
    have h2 := hLoc 2
    omega
  have hT := leaves_upper hf
  rw [total_mass] at hT
  have hMass : 3*(2*W f a+W f b) ≤ 279 := by
    have h0 := hGroup 0
    have h1 := hGroup 1
    have h2 := hGroup 2
    rcases hub_cases a with ha|ha|ha <;> subst a <;> omega
  exact excludes_three_leaves_numbers (pair_lower hf hab) hMass
    (local_lower a hLoc (fun j => (hf.1 (leafV a j)).2))

theorem find_two_minima (G : H → Nat) :
    ∃ a b : H, a≠b ∧ (∀ k, G a≤G k) ∧ (∀ k, k≠a → G b≤G k) := by
  have basic (a b : H) (hab : a≠b)
      (h0 : G a≤G 0) (h1 : G a≤G 1) (h2 : G a≤G 2)
      (g0 : (0:H)≠a → G b≤G 0) (g1 : (1:H)≠a → G b≤G 1)
      (g2 : (2:H)≠a → G b≤G 2) :
      ∃ a b : H, a≠b ∧ (∀ k, G a≤G k) ∧ (∀ k, k≠a → G b≤G k) := by
    refine ⟨a,b,hab,?_,?_⟩
    · intro k; rcases hub_cases k with h|h|h <;> subst k <;> assumption
    · intro k hk; rcases hub_cases k with h|h|h <;> subst k <;> solve
        | exact g0 hk
        | exact g1 hk
        | exact g2 hk
  by_cases a01 : G 0≤G 1 <;> by_cases a02 : G 0≤G 2 <;> by_cases a12 : G 1≤G 2
  all_goals first
    | exact basic 0 1 (by decide) (by omega) (by omega) (by omega)
        (by intro h; exact False.elim (h rfl)) (by omega) (by omega)
    | exact basic 0 2 (by decide) (by omega) (by omega) (by omega)
        (by intro h; exact False.elim (h rfl)) (by omega) (by omega)
    | exact basic 1 0 (by decide) (by omega) (by omega) (by omega)
        (by omega) (by intro h; exact False.elim (h rfl)) (by omega)
    | exact basic 1 2 (by decide) (by omega) (by omega) (by omega)
        (by omega) (by intro h; exact False.elim (h rfl)) (by omega)
    | exact basic 2 0 (by decide) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro h; exact False.elim (h rfl))
    | exact basic 2 1 (by decide) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro h; exact False.elim (h rfl))
    | omega

theorem no_three {f : I → Nat} (hf : good f) :
    ¬ (∀ v j, ∃ k : H, k≠v ∧ leafW f v j = W f k) := by
  intro h
  obtain ⟨a,b,hn,ha,hb⟩ := find_two_minima (W f)
  exact excludes_ordered hf a b hn ha hb h

def fourLabel (i : I) : Nat :=
  if i.val<3 then i.val+1 else if i.val<12 then 18-i.val
  else if i.val<15 then i.val-8 else i.val+1

theorem four_good : good fourLabel := by
  unfold good
  decide

theorem four_surjective : ∀ k : I, ∃ i : I, fourLabel i=k.val+1 := by decide

theorem four_leaf_weights : ∀ a j, leafW fourLabel a j=31 := by decide
theorem four_hub_weights :
    W fourLabel 0=61 ∧ W fourLabel 1=72 ∧ W fourLabel 2=83 := by decide

def proper (f : I → Nat) : Prop :=
    (∀ a b, a≠b → W f a≠W f b) ∧ (∀ a j, W f a≠leafW f a j)

def three_cover (f : I → Nat) : Prop :=
  ∃ x y z : Nat, (∀ a, W f a=x ∨ W f a=y ∨ W f a=z) ∧
    (∀ a j, leafW f a j=x ∨ leafW f a j=y ∨ leafW f a j=z)

theorem no_proper_three_cover {f : I → Nat} (hg : good f) (hp : proper f) :
    ¬ three_cover f := by
  rintro ⟨x,y,z,hh,hl⟩
  apply no_three hg
  intro a j
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h01 := hp.1 0 1 (by decide)
  have h12 := hp.1 1 2 (by decide)
  have h02 := hp.1 0 2 (by decide)
  have hleaf := hl a j
  have he : W f 0=leafW f a j ∨ W f 1=leafW f a j ∨ W f 2=leafW f a j := by omega
  rcases he with h|h|h
  · exact ⟨0,fun he => hp.2 a j (he ▸ h),h.symm⟩
  · exact ⟨1,fun he => hp.2 a j (he ▸ h),h.symm⟩
  · exact ⟨2,fun he => hp.2 a j (he ▸ h),h.symm⟩

theorem four_proper : proper fourLabel := by
  unfold proper
  decide

end AntimagicTriangle.ThreeLeaves
