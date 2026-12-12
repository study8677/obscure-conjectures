import LiteralVincular
import FinalSymmetry

namespace LiteralVincular

def aWordLabel (w : List Nat) : Nat × Nat :=
  ((recordsLeft [] w).length,w.length-(recordsLeft [] w).length)

def aShape (w : List Nat) : Prop :=
  w=[] ∨ ∃ u z v, w=(u++[z])++v ∧
    (u++[z]).Pairwise (·<·) ∧ (∀ x∈v,x<z)

theorem recordsLeft_subset (l w : List Nat) : recordsLeft l w ⊆ w := by
  induction w generalizing l with
  | nil => exact List.Subset.refl _
  | cons a w ih =>
    intro x hx
    rw [recordsLeft] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih (a::l) hx)
    · exact (List.mem_cons.mp hx).elim (fun e=>List.mem_cons.mpr (Or.inl e))
        (fun ht=>List.mem_cons_of_mem _ (ih (a::l) ht))

theorem recordsLeft_ascending (l w : List Nat) (v : w.Nodup) :
    (recordsLeft l w).Pairwise (·<·) := by
  induction w generalizing l with
  | nil => simp [recordsLeft]
  | cons a w ih =>
    have nd := List.nodup_cons.mp v
    rw [recordsLeft]
    split
    · exact ih (a::l) nd.2
    · rw [List.pairwise_cons]
      refine ⟨?_,ih (a::l) nd.2⟩
      have H (l : List Nat) (w : List Nat) (a : Nat) (ha : a∈l) :
          ∀ x∈recordsLeft l w,a≤x := by
        induction w generalizing l with
        | nil => simp [recordsLeft]
        | cons b w ih =>
          intro x hx
          rw [recordsLeft] at hx
          split at hx
          · exact ih (b::l) (List.mem_cons_of_mem _ ha) x hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · rename_i g
              exact Nat.le_of_not_gt (fun lt=>g ⟨a,ha,lt⟩)
            · exact ih (b::l) (List.mem_cons_of_mem _ ha) x hx
      intro x hx
      have e := H (a::l) w a List.mem_cons_self x hx
      have ne : x≠a := fun he=>nd.1 (he ▸ recordsLeft_subset (a::l) w hx)
      omega

theorem a_prefix_records (u v : List Nat) (z i : Nat)
    (asc : (u++[z]).Pairwise (·<·)) (low : ∀ x∈v,x<z) :
    recordsLeft [] (((u++[z])++v).take i)= (u++[z]).take i := by
  let l := u++[z]
  have asc' : l.Pairwise (·<·) := asc
  change recordsLeft [] ((l++v).take i)=_
  rw [List.take_append,recordsLeft_append,recordsLeft_of_ascending _ _ asc'.take (by simp)]
  have blank : recordsLeft ((l.take i).reverse++[]) (v.take (i-l.length))=[] := by
    by_cases e : i≤l.length
    · simp [show i-l.length=0 by omega,recordsLeft]
    · have a := List.take_of_length_le (show l.length≤i by omega)
      rw [a]
      apply recordsLeft_of_dominated
      intro x hx
      refine ⟨z,?_,low x (List.mem_of_mem_take hx)⟩
      simp [l]
  rw [blank,List.append_nil]


theorem aLabel_formed_at_max (u v : List Nat) (m : Nat)
    (asc : u.Pairwise (·<·)) (lo : ∀ x∈u++v,x<m) :
    aWordLabel (u++m::v)=(u.length+1,v.length) := by
  have e : recordsLeft [] (u++m::v)=u++[m] := by
    rw [recordsLeft_append,recordsLeft_of_ascending _ _ asc (by simp),recordsLeft]
    have hm : ¬previousGreater m (u.reverse++[]) := by
      rintro ⟨x,hx,mx⟩
      have xmem : x∈u := by simpa using hx
      have ml := lo x (List.mem_append.mpr (Or.inl xmem))
      omega
    rw [ite_eq_right hm,recordsLeft_of_dominated _ _ (fun x hx=>⟨m,List.mem_cons_self,
      lo x (List.mem_append.mpr (Or.inr hx))⟩)]
  simp [aWordLabel,e]
  omega

theorem aShape_formed_at_max (u v : List Nat) (m : Nat)
    (asc : u.Pairwise (·<·)) (lo : ∀ x∈u++v,x<m) :
    aShape (u++m::v) := by
  apply Or.inr
  refine ⟨u,m,v,by simp,?_,fun x hx=>lo x (List.mem_append.mpr (Or.inr hx))⟩
  rw [List.pairwise_append]
  refine ⟨asc,by simp,?_⟩
  intro x hx a ha
  simp at ha
  subst a
  exact lo x (List.mem_append.mpr (Or.inl hx))

theorem a_label_after_cut (w : List Nat) (m i : Nat) (shape : aShape w)
    (low : ∀ x∈w,x<m) (hi : i≤w.length) :
    let p := aWordLabel w
    let u := recordsLeft [] (w.take i)
    let v := w.drop i
    aWordLabel (u++m::v)=(min i p.1+1,w.length-i) ∧ aShape (u++m::v) := by
  have R : (recordsLeft [] (w.take i)).Pairwise (·<·) := by
    rcases shape with rfl | ⟨t,z,v,rfl,asc,h⟩
    · simp [recordsLeft]
    · rw [a_prefix_records _ _ _ _ asc h]
      exact asc.take
  have U : ∀ x∈recordsLeft [] (w.take i)++w.drop i,x<m := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · exact low x (List.mem_of_mem_take (recordsLeft_subset [] _ h))
    · exact low x (List.mem_of_mem_drop h)
  have K : (recordsLeft [] (w.take i)).length=min i (aWordLabel w).1 := by
    rcases shape with rfl | ⟨t,z,v,rfl,asc,h⟩
    · simp [aWordLabel,recordsLeft]
    · have e := a_prefix_records t v z ((t++[z])++v).length asc h
      rw [List.take_of_length_le (Nat.le_refl _) ,List.take_of_length_le (by simp)] at e
      rw [a_prefix_records _ _ _ _ asc h,aWordLabel,e,List.length_take]
  change aWordLabel (recordsLeft [] (w.take i)++m::w.drop i)=_ ∧ _
  constructor
  · rw [aLabel_formed_at_max _ _ _ R U,K,List.length_drop]
  · exact aShape_formed_at_max _ _ _ R U


theorem wordChildren_offsets (pat : Pattern) (m : Nat) (w : List Nat) :
    wordChildren pat m w=(List.range (w.length+1)).map
      (fun j=>recordOperator pat (w.take j)++m::w.drop j) := by
  change (allSplits w).map _ = _
  rw [allSplits_offsets,List.map_map]
  rfl

theorem wordLabel_mass (w : List Nat) (hs : aShape w) :
    (aWordLabel w).1+(aWordLabel w).2=w.length := by
  rcases hs with rfl | ⟨u,z,v,rfl,a,b⟩
  · rfl
  · have e := a_prefix_records u v z ((u++[z])++v).length a b
    rw [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le (by simp)] at e
    unfold aWordLabel
    rw [e]
    simp [List.length_append]

theorem reverse_range_by_sub (s : Nat) :
    ((List.range (s+1)).map (fun j=>s-j)).Perm (List.range (s+1)) := by
  have h : ((List.range (s+1)).map (fun j=>s-j)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne e
    have a' := List.mem_range.mp ha
    have b' := List.mem_range.mp hb
    apply ne
    omega
  apply (List.perm_ext_iff_of_nodup h List.nodup_range).mpr
  intro x
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (by omega)
  · intro h
    have e := List.mem_range.mp h
    exact List.mem_map.mpr ⟨s-x,List.mem_range.mpr (by omega),by omega⟩

theorem a_wordChildren_labels (w : List Nat) (m : Nat) (hs : aShape w)
    (low : ∀ x∈w,x<m) :
    ((wordChildren .left m w).map aWordLabel).Perm (VincularFrontier.aChildren (aWordLabel w)) := by
  let r := (aWordLabel w).1
  let s := (aWordLabel w).2
  have mass : r+s=w.length := wordLabel_mass w hs
  rw [wordChildren_offsets,List.map_map]
  have E : ((List.range (w.length+1)).map
      (aWordLabel ∘ fun j=>recordOperator .left (w.take j)++m::w.drop j)) =
      (List.range (w.length+1)).map (fun j=>(min j r+1,w.length-j)) := by
    apply List.map_congr_left
    intro j hj
    exact (a_label_after_cut w m j hs low (by have e:=List.mem_range.mp hj; omega)).1
  rw [E,←mass,Nat.add_assoc,List.range_add (n:=r) (m:=s+1),List.map_append,List.map_map]
  change List.Perm _ (VincularFrontier.leftRows (r,s)++VincularFrontier.rightRowsA (r,s))
  apply List.Perm.append
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro j hj
    have jh:=List.mem_range.mp hj
    simp [show min j r=j by omega]
  · have e : ((List.range (s+1)).map ((fun j=>(min j r+1,r+s-j)) ∘ (r+·))) =
        ((List.range (s+1)).map (fun j=>(r+1,s-j))) := by
      apply List.map_congr_left
      intro j _
      simp [show min (r+j) r=r by omega,show r+s-(r+j)=s-j by omega]
    rw [e]
    simpa [VincularFrontier.rightRowsA,List.map_map,Function.comp_def] using
      (reverse_range_by_sub s).map (fun d=>(r+1,d))

theorem word_children_bound (pat : Pattern) (m : Nat) (w : List Nat)
    (lo : ∀ a∈w,a<m) (t : List Nat) (ht : t∈wordChildren pat m w) (x : Nat) (hx : x∈t)
    (rightSubset : ∀ u, recordsRight u ⊆ u) : x<m+1 := by
  rw [wordChildren_offsets] at ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp hx with h|h
  · have e : x∈w.take i := by
      cases pat with
      | left => exact recordsLeft_subset [] _ h
      | right => exact rightSubset _ h
    exact Nat.lt_succ_of_lt (lo x (List.mem_of_mem_take e))
  · rcases List.mem_cons.mp h with he|ht
    · rw [he]
      omega
    · exact Nat.lt_succ_of_lt (lo x (List.mem_of_mem_drop ht))

theorem recordsRight_subset (w : List Nat) : recordsRight w ⊆ w := by
  induction w with
  | nil => exact List.Subset.refl _
  | cons a w ih =>
    intro x hx
    rw [recordsRight] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih hx)
    · exact (List.mem_cons.mp hx).elim (fun e=>List.mem_cons.mpr (Or.inl e))
        (fun ht=>List.mem_cons_of_mem _ (ih ht))

theorem activeWordPool_bound (pat : Pattern) (n : Nat) (w : List Nat)
    (hw : w∈activeWordPool pat n) : ∀ x∈w,x<n := by
  induction n generalizing w with
  | zero =>
    simp [activeWordPool] at hw
    simp [hw]
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hw
    intro x hx
    exact word_children_bound pat n t (ih t ht) w hh x hx recordsRight_subset

theorem aWordPool_shape (n : Nat) (w : List Nat) (hw : w∈activeWordPool .left n) : aShape w := by
  induction n generalizing w with
  | zero => exact Or.inl (by simpa [activeWordPool] using hw)
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hw
    rw [wordChildren_offsets] at hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    exact (a_label_after_cut t n i (ih t ht) (activeWordPool_bound .left n t ht)
      (by have e:=List.mem_range.mp hi; omega)).2

theorem aWordPool_label_transport (n : Nat) :
    ((activeWordPool .left n).map aWordLabel).Perm (VincularFrontier.aGeneration n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [activeWordPool,VincularFrontier.aGeneration,List.map_flatMap]
    refine (flatMap_perm_blocks _ _ (VincularFrontier.aChildren ∘ aWordLabel) ?_).trans ?_
    · intro w h
      exact a_wordChildren_labels w n (aWordPool_shape n w h) (activeWordPool_bound .left n w h)
    · have e := ih.flatMap_right VincularFrontier.aChildren
      rwa [List.flatMap_map] at e

end LiteralVincular
