import SwitchFiber
import RightRecords

namespace PoweredCatalan.RightRecords
open PoweredCatalan.CallanGrowth

theorem marks_mem (x : Nat) (w : List Nat) (h : x∈marks w) : x∈w := by
  induction w with
  | nil => cases h
  | cons y w ih =>
    simp only [marks] at h
    split at h
    · exact (List.mem_cons.mp h).elim (fun e=>List.mem_cons.mpr (Or.inl e)) (fun e=>List.mem_cons_of_mem _ (ih e))
    · exact List.mem_cons_of_mem _ (ih h)

theorem dominates_minimum (sep x : Nat) (R : List Nat)
    (hr : R≠[]) (pos : ∀ y∈R,sep<y) :
    dominates x (sep::R)=dominates x R := by
  change (decide (sep<x) && dominates x R)=_
  cases hd : dominates x R with
  | false => simp
  | true =>
    cases R with
    | nil => contradiction
    | cons y t =>
      have a := pos y (by simp)
      have b := (dominates_correct _ _).mp hd y (by simp)
      simp [show sep<x by omega]

theorem marks_sep (sep : Nat) (R : List Nat) (hr : R≠[])
    (pos : ∀ y∈R,sep<y) : marks (sep::R)=marks R := by
  have no : dominates sep R≠true := by
    intro h
    cases R with
    | nil => contradiction
    | cons y r =>
      have a := pos y (by simp)
      have b := (dominates_correct _ _).mp h y (by simp)
      omega
  simp [marks,no]

theorem marks_split_minimum (sep : Nat) (L R : List Nat) (hr : R≠[])
    (pos : ∀ y∈R,sep<y) :
    marks (L++sep::R)=((marks L).filter fun x=>dominates x R)++marks R := by
  induction L with
  | nil => simpa only [List.nil_append,marks,List.filter_nil] using marks_sep sep R hr pos
  | cons x w ih =>
    have hd : dominates x (w++sep::R)=(dominates x w && dominates x R) := by
      rw [dominates_append,dominates_minimum sep x R hr pos]
    simp only [List.cons_append,marks,hd,ih]
    cases h1 : dominates x w <;> cases h2 : dominates x R <;> simp_all

theorem marks_last_minimum (sep : Nat) (L : List Nat) (pos : ∀ y∈L,sep<y) :
    marks (L++[sep])=marks L++[sep] := by
  induction L with
  | nil => simp [marks,dominates]
  | cons x w ih =>
    have hx := pos x (by simp)
    have ht := ih (fun y hy=>pos y (by simp [hy]))
    have hD : dominates x (w++[sep])=dominates x w := by
      rw [dominates_append]
      simp [dominates,hx]
    simp only [List.cons_append,marks,hD,ht]
    split <;> rfl

theorem marks_relabel (w : List Nat) (g : Nat→Nat)
    (ord : ∀ a∈w, ∀ b∈w, g a<g b ↔ a<b) :
    marks (w.map g)=(marks w).map g := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ht := ih (fun a ha b hb=>ord a (by simp [ha]) b (by simp [hb]))
    have eq : dominates (g x) (w.map g)=dominates x w := by
      apply Bool.eq_iff_iff.mpr
      rw [dominates_correct,dominates_correct]
      constructor
      · intro h y hy
        exact (ord y (by simp [hy]) x (by simp)).mp (h (g y) (List.mem_map.mpr ⟨y,hy,rfl⟩))
      · intro h y hy
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
        exact (ord t (by simp [ht]) x (by simp)).mpr (h t ht)
    simp only [List.map_cons,marks,eq,ht]
    split <;> rfl

theorem marks_standard (w : List Nat) : marks (standard w)=(marks w).map (rankOf w) := by
  rw [standard_ranks,marks_relabel _ _ (fun a ha b hb=>rank_lt w a b ha hb)]

theorem dominates_iff_top (x z : Nat) (R : List Nat) (hz : z∈R)
    (top : ∀ y∈R,y≤z) :
    dominates x R=true ↔ z<x := by
  rw [dominates_correct]
  exact ⟨fun h=>h z hz,fun h y hy=>by have e:=top y hy; omega⟩

theorem marks_low_right (sep : Nat) (L R : List Nat) (cap z : Nat)
    (pos : ∀ y∈R,sep<y) (hz : z∈R) (zc : cap≤z) :
    (marks (L++sep::R)).filter (fun x=>decide (x≤cap)) =
      (marks R).filter (fun x=>decide (x≤cap)) := by
  have nr : R≠[] := fun h=>by simp [h] at hz
  rw [marks_split_minimum _ _ _ nr pos,List.filter_append]
  suffices he : (((marks L).filter (fun x=>dominates x R)).filter (fun x=>decide (x≤cap)))=[] by
    rw [he,List.nil_append]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have hy := (dominates_correct x R).mp (List.mem_filter.mp hx).2 z hz
  simp [show ¬x≤cap from by omega]

theorem sorted_rank_cut (w : List Nat) (z x : Nat) (hx : x∈w) :
    
    x<z ↔ rankOf w x≤w.countP (fun y=>decide (y<z)) := by
  let a := ordered w
  let i := a.idxOf x
  have im : i<a.length := List.idxOf_lt_length_iff.mpr ((ordered_mem x w).mpr hx)
  have iv : a[i]=x := List.getElem_idxOf im
  have perm : a.Perm w := ordered_perm w
  have op : a.Pairwise (·≤·) := ordered_sorted w
  have cp : a.countP (fun y=>decide (y<z))=w.countP (fun y=>decide (y<z)) :=
    perm.countP_eq _
  rw [← cp]
  change x<z ↔ i+1≤a.countP _
  constructor
  · intro xz
    have htake : (a.take (i+1)).countP (fun y=>decide (y<z))=i+1 := by
      rw [List.countP_eq_length_filter]
      have hAll : (a.take (i+1)).filter (fun y=>decide (y<z))=a.take (i+1) := by
        apply List.filter_eq_self.mpr
        intro y hy
        obtain ⟨j,hj,hval⟩ := List.mem_iff_getElem.mp hy
        simp only [List.length_take] at hj
        rw [List.getElem_take] at hval
        have ky : y≤x := by
          by_cases ji : j=i
          · subst j; omega
          · have r := (List.pairwise_iff_getElem.mp op) j i (by omega) im (by omega)
            rw [iv,hval] at r
            exact r
        simp [show y<z by omega]
      rw [hAll,List.length_take]
      omega
    have e := congrArg (List.countP (fun y=>decide (y<z))) (List.take_append_drop (i+1) a)
    rw [List.countP_append,htake] at e
    omega
  · intro j
    by_cases hz : x<z
    · exact hz
    · have hd : (a.drop i).countP (fun y=>decide (y<z))=0 := by
        rw [List.countP_eq_length_filter]
        suffices e : ((a.drop i).filter (fun y=>decide (y<z)))=[] by rw [e]; rfl
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp hy
        simp only [List.length_drop] at hk
        rw [List.getElem_drop] at hval
        have ky : x≤y := by
          by_cases ki : k=0
          · subst k; simp_all
          · have r := (List.pairwise_iff_getElem.mp op) i (i+k) im (by omega) (by omega)
            rw [iv,hval] at r
            exact r
        simp [show ¬y<z by omega]
      have e := congrArg (List.countP (fun y=>decide (y<z))) (List.take_append_drop i a)
      rw [List.countP_append,hd] at e
      have b := List.countP_le_length (p:=fun y=>decide (y<z)) (l:=a.take i)
      simp only [List.length_take] at b
      omega


theorem count_right_split (sep : Nat) (L R : List Nat) (z : Nat)
    (pos : ∀ y∈R,sep<y) (hz : z∈R) (top : ∀ y∈R,y≤z) (disj : z∉L) :
    (marks (L++sep::R)).length =
      (marks (standard R)).length +
        ((marks (standard L)).filter (fun x=>decide (L.countP (fun y=>decide (y<z))<x))).length := by
  have hr : R≠[] := fun e=>by simp [e] at hz
  rw [marks_split_minimum _ _ _ hr pos,List.length_append,marks_standard R,marks_standard L,
    List.length_map,List.filter_map,List.length_map,Nat.add_comm]
  congr 1
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [dominates_iff_top _ _ _ hz top]
  change z<x ↔ decide (L.countP (fun y=>decide (y<z)) < rankOf L x)=true
  simp only [decide_eq_true_eq]
  have h := sorted_rank_cut L z x (marks_mem _ _ hx)
  have ne : x≠z := fun e=>disj (e ▸ marks_mem _ _ hx)
  omega

theorem marks_right_small (sep : Nat) (L R : List Nat) (cutoff : Nat)
    (pos : ∀ y∈R,sep<y) (nd : R.Nodup) (hc : 0<cutoff ∧ cutoff≤R.length) :
    (marks (L++sep::R)).filter (fun x=>decide (x≤valueAt R (cutoff-1)-1)) =
      (((marks (standard R)).filter (fun x=>decide (x<cutoff))).map (fun j=>valueAt R (j-1))) := by
  have hmin : cutoff-1<R.length := by omega
  let z := valueAt R (cutoff-1)
  have hz := valueAt_mem R (cutoff-1) hmin
  rw [marks_low_right sep L R _ z pos hz (by dsimp [z]; omega),marks_standard,List.filter_map,List.map_map]
  have eq : List.filter (fun x=>decide (x≤z-1)) (marks R) =
      List.filter ((fun x=>decide (x<cutoff)) ∘ rankOf R) (marks R) := by
    apply List.filter_congr
    intro x hx
    have mem := marks_mem _ _ hx
    have rnk : rankOf R z=cutoff := by
      dsimp [z]
      rw [valueAt_eq_get R _ hmin,rank_eq_position R nd]
      omega
    rw [show (z-1)=(valueAt R (cutoff-1)-1) from rfl]
    change decide (x≤z-1)=decide (rankOf R x<cutoff)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [←rnk,rank_lt R x z mem hz]
    have pz := pos z hz
    omega
  change ((marks R).filter fun x=>decide (x≤z-1))=_
  rw [eq]
  symm
  suffices h : List.map ((fun j => valueAt R (j - 1)) ∘ rankOf R) (List.filter ((fun x=>decide (x<cutoff)) ∘ rankOf R) (marks R)) =
      List.map id (List.filter ((fun x=>decide (x<cutoff)) ∘ rankOf R) (marks R)) by simpa only [List.map_id] using h
  apply List.map_congr_left
  intro x hx
  exact (valueAt_rank R x (marks_mem _ _ (List.mem_filter.mp hx).1))

theorem marked_trunc_complement (w : List Nat) (d : Nat) :
    (marks w).length =
      ((marks w).filter (fun x=>decide (x≤d))).length +
        ((marks w).filter (fun x=>decide (d<x))).length := by
  induction w with
  | nil => simp [marks]
  | cons x w ih =>
    simp only [marks]
    split
    · by_cases a : x≤d
      · simp [a,show ¬d<x by omega]; omega
      · simp [a,show d<x by omega]; omega
    · exact ih

end PoweredCatalan.RightRecords
