; Relay constructs proof terms in the HOTG signature of each verified document.
; The preamble and the five .mg sources are explicit --relay-input grants.
!(import! &self hotg)
!(import-as! &self megalodon mg)
!(import! &self relay (reverse))

(= (constant $t $alias) (Tm.named (hotg:id $t $alias)))
(= (term $t $alias $args)
   (foldl-atom $args (constant $t $alias) $f $x (Tm.app $f $x)))
(= (eq-set $t $x $y)
   (Tm.app (Tm.app (Tm.typeApp (constant $t "eq") (Tp.base 0)) $x) $y))
(= (instantiate $proof $terms $premises)
   (let $result (foldl-atom $terms $proof $p $x (Pf.termApp $p $x))
      (foldl-atom $premises $result $p $h (Pf.proofApp $p $h))))
(= (cite $t $alias $terms $premises)
   (instantiate (Pf.known (hotg:id $t $alias)) $terms $premises))

; Introduce the set variables outside the hypotheses. Object and proof
; indices are counted separately. Require the exact closed conclusion.
(= (shows $t $n $hypotheses $goal $proof)
   (let $types (map-atom (range-atom 0 $n) $_ (Tp.base 0))
     (typed-proof $t $types $hypotheses $goal $proof)))
(= (typed-proof $t $types $hypotheses $goal $proof)
   (let* (($hs (reverse $hypotheses)) ($xs (reverse $types))
          ($claim (foldl-atom $hs $goal $rest $h (Tm.imp $h $rest)))
          ($body (foldl-atom $hs $proof $rest $h (Pf.proofLam $h $rest)))
          ($expected (foldl-atom $xs $claim $rest $tp (Tm.all $tp $rest)))
          ($article (foldl-atom $xs $body $rest $tp (Pf.termLam $tp $rest)))
          ($w (mg:try-check $t (mg:empty-context) $article)))
     (if (mg:is-theorem $w)
         (and (mg:is-valid $w) (== (mg:proposition $w) $expected))
         False)))

; A valid truth value and its negation can feed deduction.
(= (truth $t)
   (let* (($x (Tm.db 0))
          ($neg (term $t "Truth_Negation" ($x)))
          ($given (term $t "ValidSTV" ($x)))
          ($proof (cite $t "Truth_Negation_closed" ($x) ((Pf.hyp 0))))
          ($deduction (term $t "Truth_Deduction" ($x $neg))))
     (shows $t 1 ($given) (term $t "ValidSTV" ($deduction))
        (cite $t "Truth_Deduction_closed" ($x $neg) ((Pf.hyp 0) $proof)))))

; A second strip still leaves no orphan at the head. Quantify over
; both cleanup functions in the source section, just as the article does.
(= (history $t)
   (let* (($f (Tm.db 2)) ($g (Tm.db 1)) ($xs (Tm.db 0))
          ($endo (Tp.arr (Tp.base 0) (Tp.base 0)))
          ($first (term $t "drop_leading_tools" ($f $g $xs)))
          ($second (term $t "drop_leading_tools" ($f $g $first)))
          ($given (term $t "ValidSeq" ($xs)))
          ($valid (cite $t "drop_leading_tools_valid" ($f $g $xs) ((Pf.hyp 0)))))
     (typed-proof $t ($endo $endo (Tp.base 0)) ($given)
        (term $t "NoLeadingTool" ($f $g $second))
        (cite $t "drop_leading_tools_NoLeadingTool" ($f $g $first) ($valid)))))

; For every prior counter the new input resets the clock. A nop in
; the same turn still starts a fresh burst and takes the slow wait.
(= (after-nop $t $input $fresh $wait)
   (let* (($zero (hotg:ordinal $t 0)) ($one (hotg:ordinal $t 1))
          ($reset (eq-set $t (term $t "next_auto" ((Tm.db 0) $input $one)) $zero))
          ($burst (eq-set $t (term $t "next_new_burst" ($input $one)) $fresh))
          ($pause (eq-set $t (term $t "did_slow_wait" ((Tm.db 0) $input $one)) $wait))
          ($goal (term $t "and" ((term $t "and" ($reset $burst)) $pause))))
     (shows $t 1 () $goal
       (cite $t "nop_forces_slow_wait_and_burst" ((Tm.db 0) $input) ()))))

; Refute each old endpoint inside HOTG. If an observed bit equals
; zero as well as one, transitivity contradicts the ordinal theorem.
(= (nonzero $t $value $is-one)
   (let* (($z (hotg:ordinal $t 0)) ($o (hotg:ordinal $t 1))
          ($absurd (cite $t "eq_i_tra" ($z $value $o) ((Pf.hyp 0) $is-one)))
          ($neq (cite $t "nat_0_neq_1" () ())))
     (shows $t 1 ((eq-set $t $z $value)) (constant $t "False")
       (cite $t "notE" ((eq-set $t $z $o)) ($neq $absurd)))))
(= (refute-old-turn $t)
   (let* (($z (hotg:ordinal $t 0)) ($o (hotg:ordinal $t 1)) ($prior (Tm.db 0))
          ($clock (eq-set $t (term $t "next_auto" ($prior $o $o)) $z))
          ($burst (term $t "next_new_burst" ($o $o)))
          ($pause (term $t "did_slow_wait" ($prior $o $o)))
          ($fresh (eq-set $t $burst $o)) ($wait (eq-set $t $pause $o))
          ($pair (term $t "and" ($clock $fresh)))
          ($whole (cite $t "nop_forces_slow_wait_and_burst" ($prior $o) ()))
          ($both (cite $t "andEL" ($pair $wait) ($whole))))
     (and (nonzero $t $burst (cite $t "andER" ($clock $fresh) ($both)))
          (nonzero $t $pause (cite $t "andER" ($pair $wait) ($whole))))))

; Discharge the hypotheses of each checkpoint and project the equality
; out of the conjunction of exact recovery and pairing.
(= (recover $t $n $saved $premises $proof)
   (let* (($length (term $t "seq_len" ($saved)))
          ($written (term $t "seq_concat" ($saved (Tm.db 0))))
          ($goal (eq-set $t (term $t "seq_take" ($length $written)) $saved))
          ($pairs (term $t "ToolPaired" ($saved))))
     (shows $t $n $premises $goal (cite $t "andEL" ($goal $pairs) ($proof)))))
(= (preserve-input $t)
   (let* (($s (Tm.db 2)) ($u (Tm.db 1)) ($rest (Tm.db 0))
          ($msg (term $t "Msg" ((constant $t "RoleUser") $u)))
          ($saved (term $t "seq_push" ($s $msg)))
          ($proof (cite $t "checkpoint_preserves_user_input" ($s $u $rest)
                    ((Pf.hyp 2) (Pf.hyp 1) (Pf.hyp 0)))))
     (recover $t 3 $saved
       ((term $t "IsSeq" ($s)) (term $t "ToolPaired" ($s)) (term $t "IsSeq" ($rest))) $proof)))
(= (preserve-block $t)
   (let* (($s (Tm.db 3)) ($a (Tm.db 2)) ($tools (Tm.db 1)) ($rest (Tm.db 0))
          ($msg (term $t "Msg" ((constant $t "RoleAssistant") $a)))
          ($saved (term $t "seq_concat" ((term $t "seq_push" ($s $msg)) $tools)))
          ($proof (cite $t "checkpoint_commits_atomic_tool_block" ($s $a $tools $rest)
                    ((Pf.hyp 4) (Pf.hyp 3) (Pf.hyp 2) (Pf.hyp 1) (Pf.hyp 0)))))
     (recover $t 4 $saved
       ((term $t "IsSeq" ($s)) (term $t "ToolPaired" ($s)) (term $t "IsSeq" ($tools))
        (term $t "AllTools" ($tools)) (term $t "IsSeq" ($rest))) $proof)))
(= (turn $t)
   (let* (($one (hotg:ordinal $t 1)) ($zero (hotg:ordinal $t 0)))
     (and (and (preserve-input $t) (preserve-block $t))
       (and (and (after-nop $t $one $one $one) (after-nop $t $zero $one $one))
            (refute-old-turn $t)))))

; Two arrivals to a bounded transcript give the same tail as one.
(= (chunks $t)
   (let* (($k (Tm.db 3)) ($buf (Tm.db 2)) ($a (Tm.db 1)) ($b (Tm.db 0))
          ($lhs (term $t "buf_feed" ($k (term $t "buf_feed" ($k $buf $a)) $b)))
          ($rhs (term $t "buf_feed" ($k $buf (term $t "seq_concat" ($a $b)))))
          ($general (cite $t "transcript_tail_chunk_invariance" ($k) ((Pf.hyp 3)))))
     (shows $t 4
       ((term $t "In" ($k (constant $t "omega"))) (term $t "IsSeq" ($buf))
        (term $t "IsSeq" ($a)) (term $t "IsSeq" ($b)))
       (eq-set $t $lhs $rhs)
       (instantiate $general ($buf $a $b) ((Pf.hyp 2) (Pf.hyp 1) (Pf.hyp 0))))))

; If no item was omitted then the requested count fits the cap.
(= (capacity $t)
   (let* (($n (Tm.db 1)) ($k (Tm.db 0))
          ($p (eq-set $t (term $t "cap_omitted" ($n $k)) (hotg:ordinal $t 0)))
          ($q (term $t "SNoLe" ($n $k)))
          ($first (cite $t "cap_omitted_zero_iff" ($n) ((Pf.hyp 2))))
          ($both (instantiate $first ($k) ((Pf.hyp 1)))))
     (shows $t 2
       ((term $t "In" ($n (constant $t "omega"))) (term $t "In" ($k (constant $t "omega"))) $p)
       $q (cite $t "iffEL" ($p $q) ($both (Pf.hyp 0))))))

; Keep the first error after both providers throw. A refusal is a
; different premise and would return the result of the second call.
(= (both-fail $t)
   (let* (($m (Tm.db 6)) ($b (Tm.db 5)) ($ok (Tm.db 4)) ($refused (Tm.db 3))
          ($x (Tm.db 2)) ($works (Tm.db 1)) ($y (Tm.db 0))
          ($set (Tp.base 0)) ($prop (Tp.prop))
          ($first (term $t "ResErr" ($x))) ($second (term $t "ResErr" ($y)))
          ($out (term $t "backup_dispatch" ($m $b $ok $refused $first $works $second)))
          ($goal (eq-set $t (term $t "out_res" ($out)) $first))
          ($count (eq-set $t (term $t "out_calls" ($out)) (hotg:ordinal $t 2)))
          ($lemma (cite $t "fallback_double_error_preserves_primary_error" ($m $b) ((Pf.hyp 2))))
          ($pair (instantiate $lemma ($ok $refused $x $works $y) ((Pf.hyp 1) (Pf.hyp 0)))))
     (typed-proof $t ($set $set $prop $prop $set $prop $set)
       ((term $t "UseBackup" ($m $b)) (term $t "not" ($ok)) (term $t "not" ($works)))
       $goal (cite $t "andEL" ($goal $count) ($pair)))))

(= (extensions $t) (and (capacity $t) (both-fail $t)))

; The file is the proof source. Counts and names are never authority.
(= (audit $label $file $count $more)
   (case (mg:check-document (&preamble) $file ((theory egal) forbid-holes))
     (((Megalodon.document $t $_ verified
         (summary (theorems $k) (checked $c) (verified $v)
           (admitted 0) (aby 0) (dependent 0) (unfinished 0) (out-of-budget 0)
           (document-axioms 0) (aby-steps-tried 0) (aby-steps-proved 0)) $_entries)
       (if (== ($k $c $v) ($count $count $count))
         (if (== ($more $t) True) (Verified $label $count) (Failed $label derived-claim))
         (Failed $label theorem-count)))
      ($else (Failed $label document)))))

!(audit Truth &nal 63 truth)
!(audit History &experience 117 history)
!(audit CheckpointsAndPacing &loop 46 turn)
!(audit Transcript &boundaries 48 chunks)
!(audit LimitsAndFallback &extensions 47 extensions)
