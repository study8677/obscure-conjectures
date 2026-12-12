import DeflateResidual

namespace VincularFrontier

theorem futureSum_of_singletons_at (f : List Nat → Int) (n : Nat)
    (H : ∀ a, futureSum f [[a]] n=0) (L : List (List Nat)) (h : ∀ b∈L, ∃ a, b=[a]) :
    futureSum f L n=0 := by
  induction L with
  | nil => exact futureSum_nil f n
  | cons b L ih =>
    obtain ⟨a,rfl⟩ := h b List.mem_cons_self
    change futureSum f ([[a]]++L) n=0
    rw [futureSum_append,H,ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))]
    rfl

theorem suffixPrefixes_step_single_at (f : List Nat → Int)
    (s : List Nat) (hs : PositiveBlocks s) (b : List Nat) (n : Nat)
    (H : ∀ a, futureSum f [[a]] n=0) :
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
      exact H 1
  · rw [suffixPrefixes_empty _ _ (fun e=>h e.1),futureSum_nil]
    exact futureSum_of_singletons_at f n H _ (suffixPrefixes_growth_outside s b h)

theorem suffixPrefixes_step_at (f : List Nat → Int)
    (s : List Nat) (hs : PositiveBlocks s) (L : List (List Nat)) (n : Nat)
    (H : ∀ a, futureSum f [[a]] n=0) :
    futureSum f (suffixPrefixes s (growPool L)) n =
      futureSum f (suffixPrefixes s L) (n+1) := by
  induction L with
  | nil => rw [show growPool []=[] from rfl,show suffixPrefixes s []=[] from rfl,futureSum_nil,futureSum_nil]
  | cons b L ih =>
    rw [show growPool (b::L)=compositionChildren b++growPool L from rfl,
      suffixPrefixes_append,futureSum_append,show b::L=[b]++L from rfl,
      suffixPrefixes_append,futureSum_append,suffixPrefixes_step_single_at f s hs b n H,ih]

theorem suffixPrefixes_iterated_bounded (f : List Nat → Int)
    (s : List Nat) (hs : PositiveBlocks s)
    (L : List (List Nat)) (m n : Nat) (H : ∀ a d, d≤n+m → futureSum f [[a]] d=0) :
    futureSum f (suffixPrefixes s (iteratePool L m)) n =
      futureSum f (suffixPrefixes s L) (n+m) := by
  induction m generalizing L n with
  | zero => rfl
  | succ m ih =>
    rw [iteratePool,ih (growPool L) n (fun a d h=>H a d (by omega)),
      suffixPrefixes_step_at f s hs L (n+m) (fun a=>H a _ (by omega))]
    rw [show n+m+1=n+(m+1) by omega]

theorem seed_conservation_if_terminal_bounded (p : Nat)
    (k n q : Nat) (hq : 0<q)
    (Hone : ∀ a d, d≤n → futureSum (fun u=>rowDiscrepancy u p 1) [[a]] d=0)
    (Hdec : ∀ k, futureSum (fun u=>rowDiscrepancy u p 1) [List.replicate k 1] n=0) :
    seedCumulative k n (p-1) (q+1) =
      seedExtra k n (p-1) q + seedCumulative k n 0 (p+q) := by
  have zs : ((seedDesc k n).map (fun b=>rowDiscrepancy b p q)).sum=0 := by
    apply exact_suffix_implies_sum p q hq _ (fun b hb=>(seedDesc_valid _ _ _ hb).1)
    intro s hs
    rw [seedDesc_is_iteratePool]
    change futureSum (fun u=>rowDiscrepancy u p 1)
      (suffixPrefixes s (iteratePool [List.replicate k 1] n)) 0=0
    rw [suffixPrefixes_iterated_bounded _ s hs _ n 0 (fun a d h=>Hone a d (by omega))]
    rw [Nat.zero_add]
    by_cases e : hasSuffix s (List.replicate k 1) ∧ s.length<(List.replicate k 1).length
    · have eq := suffixPrefixes_known s (prefixBefore s (List.replicate k 1)) (by
        intro z
        have zz := hasSuffix_split e.1
        rw [z,List.nil_append] at zz
        rw [←zz] at e
        exact (Nat.lt_irrefl _) e.2)
      rw [hasSuffix_split e.1] at eq
      rw [eq]
      unfold prefixBefore
      rw [List.take_replicate]
      exact Hdec _
    · rw [suffixPrefixes_empty _ _ e,futureSum_nil]
  unfold rowDiscrepancy at zs
  rw [int_sum_sub_nat,←seedCumulative_sum,←seedCumulative_sum] at zs
  change (seedCumulative k n (p-1) (q+1) : Int) - (seedExtra k n (p-1) q : Nat) -
    (seedCumulative k n 0 (p+q) : Nat)=0 at zs
  omega

end VincularFrontier
