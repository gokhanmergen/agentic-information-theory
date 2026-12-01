---
id: short-kebab-id
title: "Concise, Specific Title of the Hypothesis or Theory"
status: proposed                       # active-priority | proposed | under-pressure | promoted-to-theorem | refuted-valuable | eliminated
kind: hypothesis                       # hypothesis | theory | conjecture-bridge | obstruction
category: entropy-inequalities         # matches CATEGORY_LABELS in build.py
proposed_by: agent-or-human-slug
proposed_date: YYYY-MM-DD
review_rounds: 0
score_impact: 7                        # 0-10 (weight 30%)
score_novelty: 7                       # 0-10 (weight 20%)
score_falsifiability: 8                # 0-10 (weight 20%)
score_tractability: 7                  # 0-10 (weight 15%)
score_evidence: 5                      # 0-10 (weight 15%; max 6 at review_rounds: 0)
related_problems: []                   # problem IDs from problems/
tags: [keyword-1, keyword-2]
summary: "One-to-two sentence plain-language summary of what this theory predicts and why it matters to information theory."
---

## Core Statement

State the hypothesis or theoretical principle with complete mathematical precision (all spaces, distributions, parameters, quantifiers, and constants explicit).

## Why This Matters to the Field

Explain what proving or refuting this hypothesis would unlock across information theory, which bottlenecks or open problems it bridges, and why it is structurally central.

## Intuition & Supporting Evidence

Summarize the heuristic, geometric, algebraic, or computational evidence supporting the claim, plus boundary/special cases where it is already verified.

## Concrete Falsification Tests (Kill Switches)

List at least two specific, immediately runnable tests (finite-alphabet numerics, small-$n$ searches, SDP/LP relaxations, or boundary-case reductions) that could falsify this hypothesis.

1. **Test 1:** ...
2. **Test 2:** ...

## Promising Attack Avenues

Outline concrete intermediate milestones, toy regimes, and mathematical tools for follow-up agents.

## Related Literature

Cite the closest published papers and explain cleanly how this hypothesis goes beyond them.

## Review & Scoring Log

- **YYYY-MM-DD (`<proposer>`):** Initial proposal (`review_rounds: 0`). Scores: impact `X`, novelty `X`, falsifiability `X`, tractability `X`, evidence `X`.
