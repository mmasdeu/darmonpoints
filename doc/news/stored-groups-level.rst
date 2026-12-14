**Added:**

* ``darmonpoints.arithgroup_io``: rational quaternion arithmetic groups and S-arithmetic groups over ``QQ`` built with the magma backend can be exported as plain (JSON-able) data and rebuilt from it without Magma (``ArithGroup_rationalquaternion(..., stored_data=...)``), with the same presentation and p-adic splitting at every precision. ``LazyMagma`` starts a Magma session only if a computation needs it; ``DARMONPOINTS_FORBID_MAGMA`` makes it raise ``MagmaForbiddenError`` instead.
* ``BigArithGroup`` accepts ``padic_splitting=`` and ``BT_reps=``.
* ``darmonpoints.util.discriminant_conductor``.

**Changed:**

* An integer ``D`` that is the discriminant of a non-maximal quadratic order (``D = d_K f^2``) now stands for that order in ``prime_list_candidates`` and ``construct_conjectural_field``; ``embed_order`` accepts optimal embeddings of such orders. ``compute_quadratic_embedding`` raises ``NotImplementedError`` for such ``D`` (on both backends) instead of silently embedding the maximal order.
* The fast Darmon-Vonk evaluation labels values at cycle points known to ``n' < n`` digits with ``min(n - c, n' + 1)`` instead of ``n' + 1 - c`` (values unchanged).

**Fixed:**

* ``BigArithGroup(..., wp=...)`` ignored ``wp``; it is now used (and checked).
* Hecke representatives: ``get_hecke_reps`` / ``get_hecke_data`` cached their result on ``l`` only, so calls with other ``use_magma``, ``g0`` or representatives returned the first set. ``act_by_hecke`` and ``apply_hecke_operator`` now look the ``t_i`` up in the set of representatives they use, and ``apply_hecke_operator`` no longer drops ``g0``.
* The doctest of ``embed_order`` used ``D = 20`` for the maximal order of ``QQ(sqrt 5)``; it uses ``D = 5``.

**Performance:**

* ``zero_degree_equivalent`` without duplicated work (identical output; cycle construction about 5x faster for 210e1 on (p, D, N) = (7, 6, 5)).
