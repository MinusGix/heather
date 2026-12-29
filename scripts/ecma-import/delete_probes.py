"""Reuse the assignment heap to check computed ordinary deletion."""
from dataclasses import replace

from assignment_probes import ASSIGNMENTS, Case, observation

DELETIONS = replace(ASSIGNMENTS, name="deletions", prefix="delete")
TESTS = ("ConstantKey", "ChangeKey", "SymbolName", "OwnData", "Missing", "Frozen", "Closed",
         "NoSetter", "NoGetter", "ParentData", "ParentAccessor", "Shadow", "FailBase", "FailName",
         "FailConversion", "FailGetter", "FailSetter", "NullBase", "NullThrowKey", "UndefinedBase",
         "UndefinedThrowKey", "InstallByKey", "LockByKey", "LockAndThrow")


def cases():
    for test in TESTS:
        for strict in (False, True):
            yield Case("delete", test, None, strict)


def prediction(case):
    """Only the key conversion and the removal can change a descriptor."""
    test = case.fixture
    field = ["accessor", 2, 3, False, True]
    data = ["data", None, True, False, True]
    parent = data if test == "ParentData" else field if test in ("ParentAccessor", "Shadow") else None
    other = ["accessor", None, 4, False, True] if test == "ChangeKey" else None
    events = ["base"]

    def result(completion, child=None, errors=()):
        return observation([completion, events, list(errors), child, parent, other])

    if test == "FailBase":
        return result(["throw", None], field)
    events.append("index")
    if test == "FailName":
        return result(["throw", None], field)
    if test in ("NullBase", "NullThrowKey", "UndefinedBase", "UndefinedThrowKey"):
        return result(["throw", "error"], field, ["TypeError"])
    if test in ("FailGetter", "FailConversion", "ChangeKey", "InstallByKey", "LockByKey", "LockAndThrow"):
        events.append(["convert", "key", "string"])
    if test == "FailConversion":
        return result(["throw", None], field)
    if test in ("Frozen", "LockByKey", "LockAndThrow"):
        locked = ["data", None, False, False, False] if test == "Frozen" else ["accessor", 2, 3, False, False]
        if test == "LockAndThrow":
            return result(["throw", None], locked)
        if case.strict:
            return result(["throw", "error"], locked, ["TypeError"])
        return result(["ok", False], locked)
    return result(["ok", True])
