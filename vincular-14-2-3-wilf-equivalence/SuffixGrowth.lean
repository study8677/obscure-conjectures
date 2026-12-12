import ConservationRows

namespace VincularFrontier

def allButTerminal (a : Nat) : List Nat → List (List Nat)
  | [] => []
  | b::s => (List.range b |>.map fun d => (a+d)::(b-d)::s) ++ allButTerminal (a+1) s

theorem compositionChildrenAux_split_terminal (a : Nat) (b : List Nat) :
    compositionChildrenAux a b = allButTerminal a b ++ [[a+b.length]] := by
  induction b generalizing a with
  | nil => simp [compositionChildrenAux,allButTerminal]
  | cons x t ih =>
    simp [compositionChildrenAux,allButTerminal,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem compositionChildrenAux_split_suffix (a : Nat) (u s : List Nat) :
    compositionChildrenAux a (u++s) =
      (allButTerminal a u).map (·++s) ++ compositionChildrenAux (a+u.length) s := by
  induction u generalizing a with
  | nil => simp [allButTerminal]
  | cons x u ih =>
    simp [compositionChildrenAux,allButTerminal,ih,List.map_append,List.map_map,
      Function.comp_def,List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem nonterminal_nonempty (a : Nat) (u v : List Nat) (h : v ∈ allButTerminal a u) :
    2≤v.length := by
  induction u generalizing a with
  | nil => simp [allButTerminal] at h
  | cons x u ih =>
    simp only [allButTerminal,List.mem_append,List.mem_map] at h
    rcases h with ⟨d,_,rfl⟩ | h
    · simp
    · exact ih (a+1) h

theorem childAux_length_bound (a : Nat) (b c : List Nat) (h : c ∈ compositionChildrenAux a b) :
    c.length≤b.length+1 := by
  induction b generalizing a with
  | nil => simp [compositionChildrenAux] at h; subst c; simp
  | cons x b ih =>
    simp only [compositionChildrenAux,List.mem_append,List.mem_map] at h
    rcases h with ⟨d,_,rfl⟩ | h
    · simp
    · have hh := ih (a+1) h
      simp only [List.length_cons]
      omega

def prefixBefore (s b : List Nat) := b.take (b.length-s.length)
abbrev hasSuffix (s b : List Nat) := b.drop (b.length-s.length)=s

theorem hasSuffix_append (u s : List Nat) : hasSuffix s (u++s) := by
  simp [hasSuffix,List.length_append]

theorem prefixBefore_append (u s : List Nat) : prefixBefore s (u++s)=u := by
  simp [prefixBefore,List.length_append]

theorem hasSuffix_split {s b : List Nat} (hs : hasSuffix s b) :
    prefixBefore s b ++ s = b := by
  unfold hasSuffix at hs
  change b.take (b.length-s.length) ++ s = b
  calc
    _ = b.take (b.length-s.length) ++ b.drop (b.length-s.length) := congrArg _ hs.symm
    _ = b := List.take_append_drop _ _

theorem suffix_children_matching (a : Nat) (s : List Nat) (hs : PositiveBlocks s) :
    (compositionChildrenAux a s).filter (fun c=>decide (hasSuffix s c ∧ s.length<c.length)) =
      [[a]++s] := by
  cases s with
  | nil => simp [compositionChildrenAux,hasSuffix]
  | cons x t =>
    rw [compositionChildrenAux,List.filter_append]
    have h0 : 0<x := hs x List.mem_cons_self
    have tail : ((compositionChildrenAux (a+1) t).filter
        (fun c=>decide (hasSuffix (x::t) c ∧ (x::t).length<c.length)))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hm
      have z := childAux_length_bound (a+1) t c hm
      simp [z]
    rw [tail,List.append_nil,List.filter_map]
    have head : ((List.range x).filter
        ((fun c=>decide (hasSuffix (x::t) c ∧ (x::t).length<c.length)) ∘
          (fun d=>(a+d)::(x-d)::t)))=[0] := by
      have eq : (List.range x).filter
        ((fun c=>decide (hasSuffix (x::t) c ∧ (x::t).length<c.length)) ∘
          (fun d=>(a+d)::(x-d)::t))=(List.range x).filter (fun d=>d==0) := by
        apply List.filter_congr
        intro d hd
        have lt := List.mem_range.mp hd
        change decide (hasSuffix (x::t) ((a+d)::(x-d)::t) ∧ (x::t).length<((a+d)::(x-d)::t).length)=(d==0)
        simp [hasSuffix,show t.length+1+1-(t.length+1)=1 by omega,
          show x-d=x ↔ d=0 by omega]; cases d <;> rfl
      rw [eq]
      cases x with
      | zero => omega
      | succ x =>
        rw [List.range_succ_eq_map]
        simp
    rw [head]
    simp

theorem extended_suffix_children (u s : List Nat) (hs : PositiveBlocks s) :
    (compositionChildren (u++s)).filter (fun c=>decide (hasSuffix s c ∧ s.length<c.length)) =
        (compositionChildren u).map (·++s) := by
  rw [compositionChildren,compositionChildrenAux_split_suffix,List.filter_append,
    List.filter_map,suffix_children_matching _ s hs,compositionChildren,compositionChildrenAux_split_terminal,
    List.map_append,List.map_cons,List.map_nil]
  congr 1
  congr 1
  apply List.filter_eq_self.mpr
  intro b hb
  have n := nonterminal_nonempty 1 u b hb
  exact decide_eq_true ⟨hasSuffix_append b s, by simp only [List.length_append]; omega⟩

theorem outside_suffix_children_only_births (b s : List Nat) (hs : ¬hasSuffix s b)
    (h : c ∈ compositionChildren b) (hc : hasSuffix s c) : c.length≤s.length+1 := by
  have eq (a : Nat) (b : List Nat) (hn : ¬hasSuffix s b) :
    ∀ c, c∈compositionChildrenAux a b → hasSuffix s c → c.length≤s.length+1 := by
    induction b generalizing a with
    | nil =>
      intro c h _
      simp [compositionChildrenAux] at h
      subst c
      simp
    | cons x b ih =>
      intro c h hc
      simp only [compositionChildrenAux,List.mem_append,List.mem_map] at h
      rcases h with ⟨d,_,rfl⟩ | h
      · by_cases H : b.length+1+1≤s.length+1
        · exact H
        exfalso
        have len : b.length+1-s.length=(b.length-s.length)+1 := by omega
        have len2 : b.length+1+1-s.length=(b.length-s.length)+1+1 := by omega
        apply hn
        unfold hasSuffix at hc ⊢
        simp only [List.length_cons,len,len2,List.drop_succ_cons] at hc ⊢
        exact hc
      · by_cases le : s.length≤b.length
        · have hsb : ¬hasSuffix s b := by
            intro z
            apply hn
            unfold hasSuffix at z ⊢
            simp only [List.length_cons,show b.length+1-s.length=(b.length-s.length)+1 by omega,
              List.drop_succ_cons,z]
          exact ih (a+1) hsb c h hc
        · have hb := childAux_length_bound (a+1) b c h
          omega
  exact eq 1 b hs c h hc


def growPool (L : List (List Nat)) := L.flatMap compositionChildren

def iteratePool (L : List (List Nat)) : Nat → List (List Nat)
  | 0 => L
  | n+1 => iteratePool (growPool L) n

def suffixPrefixes (s : List Nat) (L : List (List Nat)) : List (List Nat) :=
  (L.filter (fun c=>decide (hasSuffix s c ∧ s.length<c.length))).map (prefixBefore s)

def allFutureZero (f : List Nat → Int) (L : List (List Nat)) : Prop :=
  ∀ n, ((iteratePool L n).map f).sum=0

theorem growPool_append (L R : List (List Nat)) :
    growPool (L++R)=growPool L++growPool R := List.flatMap_append

theorem iteratePool_append (L R : List (List Nat)) (n : Nat) :
    iteratePool (L++R) n=iteratePool L n++iteratePool R n := by
  induction n generalizing L R with
  | zero => rfl
  | succ n ih => rw [iteratePool,growPool_append,ih]; rfl

theorem suffixPrefixes_append (s : List Nat) (L R : List (List Nat)) :
    suffixPrefixes s (L++R)=suffixPrefixes s L++suffixPrefixes s R := by
  simp [suffixPrefixes,List.filter_append,List.map_append]

theorem allFutureZero_append (f : List Nat → Int) (L R : List (List Nat))
    (hL : allFutureZero f L) (hR : allFutureZero f R) :
    allFutureZero f (L++R) := by
  intro n
  rw [iteratePool_append,List.map_append,List.sum_append,hL n,hR n]
  rfl

theorem allFutureZero_nil (f : List Nat → Int) : allFutureZero f [] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem suffixPrefixes_known (s u : List Nat) (ne : u≠[]) :
    suffixPrefixes s [u++s]=[u] := by
  have on : s.length < (u++s).length := by
    have : 0<u.length := List.length_pos_iff.mpr ne
    simp only [List.length_append]
    omega
  unfold suffixPrefixes
  rw [List.filter_cons,ite_eq_left (decide_eq_true ⟨hasSuffix_append u s,on⟩)]
  simp [prefixBefore_append]

theorem suffixPrefixes_growth_known (s u : List Nat) (hs : PositiveBlocks s) :
    suffixPrefixes s (compositionChildren (u++s))=compositionChildren u := by
  rw [suffixPrefixes,extended_suffix_children u s hs,List.map_map]
  have h : prefixBefore s ∘ (fun x=>x++s)=id := funext (fun x=>prefixBefore_append x s)
  rw [h,List.map_id]

theorem suffixPrefixes_growth_outside (s b : List Nat) (h : ¬hasSuffix s b) :
    ∀ u ∈ suffixPrefixes s (compositionChildren b), ∃ a, u=[a] := by
  intro u hu
  obtain ⟨c,hc,e⟩ := List.mem_map.mp hu
  obtain ⟨hc',hk⟩ := List.mem_filter.mp hc
  have hh : hasSuffix s c ∧ s.length<c.length := of_decide_eq_true hk
  have len := outside_suffix_children_only_births b s h hc' hh.1
  have eu : u.length=1 := by
    rw [←e,prefixBefore,List.length_take]
    omega
  cases u with
  | nil => simp at eu
  | cons a u =>
    have z : u.length=0 := by simp only [List.length_cons] at eu; omega
    simp only [List.length_eq_zero_iff] at z
    exact ⟨a,by rw [z]⟩

theorem allFutureZero_of_singletons (f : List Nat → Int) (H : ∀ a, allFutureZero f [[a]])
    (L : List (List Nat)) (h : ∀ b ∈ L, ∃ a, b=[a]) :
    allFutureZero f L := by
  induction L with
  | nil => exact allFutureZero_nil f
  | cons b L ih =>
    obtain ⟨a,rfl⟩ := h b List.mem_cons_self
    exact allFutureZero_append f [[a]] L (H a)
      (ih (fun c hc=>h c (List.mem_cons_of_mem _ hc)))

def futureSum (f : List Nat → Int) (L : List (List Nat)) (n : Nat) : Int :=
  ((iteratePool L n).map f).sum

theorem futureSum_append (f : List Nat → Int) (L R : List (List Nat)) (n : Nat) :
    futureSum f (L++R) n=futureSum f L n+futureSum f R n := by
  rw [futureSum,iteratePool_append,List.map_append,List.sum_append]
  rfl

theorem futureSum_nil (f : List Nat → Int) (n : Nat) : futureSum f [] n=0 :=
  allFutureZero_nil f n

theorem suffixPrefixes_empty (s b : List Nat)
    (h : ¬(hasSuffix s b ∧ s.length<b.length)) : suffixPrefixes s [b]=[] := by
  simp [suffixPrefixes,h]

theorem hasSuffix_length (s b : List Nat) (h : hasSuffix s b) : s.length≤b.length := by
  have e := congrArg List.length h
  simp only [List.length_drop] at e
  omega

theorem suffixPrefixes_step_single (f : List Nat → Int) (H : ∀ a, allFutureZero f [[a]])
    (s : List Nat) (hs : PositiveBlocks s) (b : List Nat) (n : Nat) :
    futureSum f (suffixPrefixes s (compositionChildren b)) n =
      futureSum f (suffixPrefixes s [b]) (n+1) := by
  by_cases h : hasSuffix s b
  · have e := hasSuffix_split h
    by_cases lt : s.length<b.length
    · have ne : prefixBefore s b≠[] := by
        intro z
        rw [z,List.nil_append] at e
        rw [←e] at lt
        omega
      rw [←e,suffixPrefixes_growth_known _ _ hs,suffixPrefixes_known _ _ ne]
      simp [futureSum,iteratePool,growPool]
    · have eq : s.length=b.length := by have z:=hasSuffix_length s b h; omega
      have bs : s=b := by simpa [prefixBefore,eq] using e
      subst b
      rw [suffixPrefixes_empty _ _ (by simp),futureSum_nil]
      have hp : suffixPrefixes s (compositionChildren s)=[[1]] := by
        change suffixPrefixes s (compositionChildren ([]++s))=compositionChildren []
        exact suffixPrefixes_growth_known s [] hs
      rw [hp]
      exact H 1 n
  · rw [suffixPrefixes_empty _ _ (fun e=>h e.1),futureSum_nil]
    exact allFutureZero_of_singletons f H _ (suffixPrefixes_growth_outside s b h) n

theorem suffixPrefixes_step (f : List Nat → Int) (H : ∀ a, allFutureZero f [[a]])
    (s : List Nat) (hs : PositiveBlocks s) (L : List (List Nat)) (n : Nat) :
    futureSum f (suffixPrefixes s (growPool L)) n =
      futureSum f (suffixPrefixes s L) (n+1) := by
  induction L with
  | nil => rw [show growPool []=[] from rfl,show suffixPrefixes s []=[] from rfl,futureSum_nil,futureSum_nil]
  | cons b L ih =>
    rw [show growPool (b::L)=compositionChildren b++growPool L from rfl,
      suffixPrefixes_append,futureSum_append,show b::L=[b]++L from rfl,
      suffixPrefixes_append,futureSum_append,suffixPrefixes_step_single f H s hs b n,ih]

theorem suffixPrefixes_iterated (f : List Nat → Int)
    (H : ∀ a, allFutureZero f [[a]]) (s : List Nat) (hs : PositiveBlocks s)
    (L : List (List Nat)) (m n : Nat) :
    futureSum f (suffixPrefixes s (iteratePool L m)) n =
      futureSum f (suffixPrefixes s L) (n+m) := by
  induction m generalizing L n with
  | zero => rfl
  | succ m ih =>
    rw [iteratePool,ih,suffixPrefixes_step f H s hs]
    rw [show n+m+1=n+(m+1) by omega]

end VincularFrontier
