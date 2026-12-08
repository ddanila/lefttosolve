"""Parse retry headers shared by the GitHub and site clients."""

import datetime as dt
from email.utils import parsedate_to_datetime


def retry_deadline(now, seconds, retry_after='', reset=''):
    """Return the latest representable deadline from the delay and response headers."""
    deadline = now + dt.timedelta(seconds=seconds)
    try:
        requested = (now + dt.timedelta(seconds=int(retry_after)) if retry_after.isascii()
                     and retry_after.isdecimal() else parsedate_to_datetime(retry_after))
        if requested.tzinfo is None:
            requested = requested.replace(tzinfo=dt.timezone.utc)
        deadline = max(deadline, requested)
    except (ValueError, OverflowError, TypeError):  # Python 3.9 raises TypeError for an empty or malformed date
        pass
    if reset.isascii() and reset.isdecimal():
        try:
            deadline = max(deadline, dt.datetime.fromtimestamp(int(reset), dt.timezone.utc))
        except (ValueError, OverflowError, OSError):
            pass
    return deadline
