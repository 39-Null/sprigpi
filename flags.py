"""Admissibility of Lean 3.2.0 export flags on one inductive family.

The caller checks the type telescope, positivity and each field's universe
bound, agrees on block-wide flags, and validates the full recursor. Here
we check requests made by the export. We never enable a missing feature.
"""
from stream import Decline, Reject


FEATURES = ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim")


def validate_flags(spec, *, may_prop, always_prop, recursive, field_proofs,
                   num_ctors, indices, mutual, rec_k, rec_has_rules, excess_levels,
                   num_fields=None):
    """Validate a single type, returning normally only for admissible flags.

    may_prop is existential over universe assignments, always_prop universal.
    num_fields excludes parameters and is needed for K. A possibly-propositional
    family can have fields in Sort u when its own result is Sort u, even though
    those fields need not be proofs for every u.
    """
    if not isinstance(spec, dict) or any(type(spec.get(key)) is not bool for key in FEATURES):
        raise Decline("missing or unsupported inductive flags")
    facts = (may_prop, always_prop, recursive, field_proofs, mutual, rec_k, rec_has_rules)
    if (any(type(value) is not bool for value in facts)
            or type(excess_levels) is not int
            or any(type(n) is not int or n < 0 for n in (num_ctors, indices))
            or (num_fields is not None and (type(num_fields) is not int or num_fields < 0))
            or (always_prop and not may_prop)):
        raise Decline("incomplete inductive shape information")

    impred, k, projections, eta, large = (spec[key] for key in FEATURES)
    if impred and not always_prop:
        raise Reject("impredicativity requires a proposition in every universe")
    if always_prop and not impred and not field_proofs:
        raise Reject("non-proof field in a predicative proposition")

    if k:
        if mutual or not always_prop or num_ctors != 1:
            raise Reject("K requires a non-mutual proposition with one constructor")
        if num_fields is None:
            raise Decline("K requires the number of constructor fields")
        if num_fields != 0:
            raise Reject("K constructor has fields")
    if rec_k != k:
        raise Reject("recursor K disagrees with the inductive type")

    if projections and (impred or num_ctors != 1 or indices != 0):
        raise Reject("projections require a non-impredicative unindexed single constructor")
    if eta and (not projections or recursive):
        raise Reject("eta requires projections and a non-recursive block")

    if large:
        if impred:
            raise Reject("impredicative types cannot eliminate into arbitrary universes")
        if may_prop and (mutual or num_ctors > 1 or (num_ctors == 1 and not (k or eta))):
            raise Reject("large elimination not justified for a possible proposition")

    # Small elimination has a proposition-valued motive and no reduction
    # rules. Large elimination adds a fresh motive level even for empty types.
    if excess_levels != int(large):
        raise Reject("recursor universe count disagrees with elimination flag")
    if rec_has_rules != (large and num_ctors > 0):
        raise Reject("recursor rule presence disagrees with elimination flag")
