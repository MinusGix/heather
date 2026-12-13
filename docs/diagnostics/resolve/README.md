# resolve: names and instances

Codes for a name or a class constraint that nothing in scope answers, or
that more than one thing does.

- `resolve/unbound`: nothing in scope declares the name (a value, a type,
  or an operator no class designates here).
- `resolve/ambiguous`: more than one declaration answers it.
- `resolve/no-instance`: no instance answers a class constraint; the
  message prints the search.
